import Commuting.LemmaThree.Restriction
import Commuting.Etale.Criterion

/-! Clearing the denominators of the unit relating a local perfect
functional to the trace produces an identity in the original domain S. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group W] [Fintype W] (σ : W →* (S ≃ₐ[R] S)) (t : S →ₗ[R] R) (d : R)

structure Weight where
  n : ℕ
  a : S
  invertible : ∃ (m : ℕ) (b : S), a * b = algebraMap R S d ^ m
  sum : ∀ x, ∑ w, σ w (a*x) = algebraMap R S d ^ n * algebraMap R S (t x)

variable {σ t d} (D : Cover (localized d σ)) [IsDomain S] (hd : algebraMap R S d ≠ 0)

include D hd in
theorem choose_weight (ht : PerfectAt d t) : Nonempty (Weight σ t d) := by
  let j := algebraMap S (Over S d)
  have hj : Function.Injective j :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  obtain ⟨u,⟨hu,he⟩,_⟩ := TracePairing.perfect_twist D.tr (restrict d t) ht D.perfect
  obtain ⟨n,a,ha⟩ := Away.surj (algebraMap R S d) u
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨m,b,hb⟩ := Away.surj (algebraMap R S d) v
  refine ⟨n,a,⟨n+m,b,hj ?_⟩,fun x => hj ?_⟩
  · unfold j
    rw [map_mul,← ha,← hb,map_pow,pow_add, mul_mul_mul_comm, hv,one_mul]
  · have eq := D.trace_eq (u * j x)
    rw [← he,restrict_apply,base_apply] at eq
    unfold j at *
    rw [map_sum,map_mul,map_pow,eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← localized_apply _ σ w,map_mul,← ha,mul_comm u,mul_assoc,map_mul,map_pow,
      localized_apply,AlgEquiv.commutes]

include D hd in
theorem trace_injective {a b : S}
    (he : ∀ x, ∑ w, σ w (a*x) = ∑ w, σ w (b*x)) : a = b := by
  apply IsLocalization.injective (Over S d) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  apply D.perfect.1
  apply restrict_ext
  intro x
  apply D.injective
  let j := algebraMap S (Over S d)
  change algebraMap _ _ (D.tr (j a * j x)) = algebraMap _ _ (D.tr (j b * j x))
  unfold j
  rw [D.trace_eq,D.trace_eq,← map_mul,← map_mul]
  simp_rw [localized_apply,← map_sum,he x]

include D hd in
theorem glue (p : Weight σ t d) {e : R} (q : Weight σ t e) :
    p.a * algebraMap R S e ^ q.n = q.a * algebraMap R S d ^ p.n := by
  apply trace_injective D hd
  intro x
  rw [mul_comm p.a,mul_assoc,mul_comm q.a,mul_assoc]
  simp only [map_mul (σ _),map_pow,AlgEquiv.commutes,← Finset.mul_sum]
  simp_rw [← map_mul (σ _)]
  rw [p.sum,q.sum,mul_left_comm]

end
end Commuting.Torsor
