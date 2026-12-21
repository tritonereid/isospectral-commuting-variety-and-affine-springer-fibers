import Commuting.LemmaThree.Weight

/-! The trace representation for an arbitrary functional, before
one knows whether it induces a perfect pairing. -/
namespace Commuting.Rigid
open IsLocalization Torsor
noncomputable section
attribute [local instance] Torsor.base
variable {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group W] [Fintype W] {σ : W →* (S ≃ₐ[R] S)} (t : S →ₗ[R] R)

structure Represents (σ : W →* (S ≃ₐ[R] S)) (t : S →ₗ[R] R) (d a : S) : Prop where
  fixed : ∀ w, σ w d = d
  sum : ∀ x, ∑ w, σ w (a*x) = d * algebraMap R S (t x)

variable {r : R} (D : Cover (localized r σ)) [IsDomain S] (hd : algebraMap R S r ≠ 0)

include D hd in
theorem weight : ∃ (n : ℕ) (a : S), Represents σ t (algebraMap R S r ^ n) a := by
  let j := algebraMap S (Over S r)
  have hj : Function.Injective j :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  obtain ⟨u,hu⟩ := D.perfect.2 (restrict r t)
  have he : ∀ y, restrict r t y = D.tr (u*y) := fun y => (DFunLike.congr_fun hu y).symm
  obtain ⟨n,a,ha⟩ := Away.surj (algebraMap R S r) u
  refine ⟨n,a,fun w => by rw [map_pow,AlgEquiv.commutes],fun x => hj ?_⟩
  have eq := D.trace_eq (u * j x)
  rw [← he,restrict_apply,base_apply] at eq
  unfold j at *
  rw [map_sum,map_mul,map_pow,eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← localized_apply _ σ w,map_mul,← ha,mul_comm u,mul_assoc,map_mul,map_pow,
    localized_apply,AlgEquiv.commutes]

variable {t} {d a f b : S}
include D hd in
theorem glue (p : Represents σ t d a) (q : Represents σ t f b) : a * f = b * d := by
  apply trace_injective D hd
  intro x
  rw [mul_comm a,mul_assoc,mul_comm b,mul_assoc]
  simp only [map_mul (σ _),p.fixed,q.fixed,← Finset.mul_sum]
  simp_rw [← map_mul (σ _)]
  rw [p.sum,q.sum,mul_left_comm]

omit [IsDomain S] in
theorem Represents.move (p : Represents σ t d a) (g : S ≃+* S)
    (hw : ∀ w z, σ w (g z) = g (σ w z))
    (ht : ∀ z, algebraMap R S (t (g z)) = g (algebraMap R S (t z))) :
    Represents σ t (g d) (g a) := by
  refine ⟨fun w => by rw [hw,p.fixed],?_⟩
  intro x
  obtain ⟨z,rfl⟩ := g.surjective x
  rw [← map_mul,ht,← map_mul,← p.sum,map_sum]
  exact Finset.sum_congr rfl fun w _ => hw w _

end
end Commuting.Rigid
