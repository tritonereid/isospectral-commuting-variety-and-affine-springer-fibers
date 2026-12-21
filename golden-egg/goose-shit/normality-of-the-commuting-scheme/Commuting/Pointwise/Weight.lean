import Commuting.Rigid.Weight
import Commuting.Etale.Maps

/-! A single nonzero evaluation supported on the chosen marking
detects the value of the trace coefficient at that marking. -/
namespace Commuting.Pointwise
open Torsor IsLocalization
noncomputable section
attribute [local instance] Torsor.base
variable {k R S T W : Type*} [Field k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Group W] [Fintype W] [Algebra k S]
    (σ : W →* (S ≃ₐ[R] S)) (d : R) (f : S →ₐ[R] T)
    (φ : S →ₐ[k] k) (hd : φ (algebraMap R S d) ≠ 0)

theorem isolate (base : ∀ (w : W) a, σ w (algebraMap k S a) = algebraMap k S a)
    (free : ∀ w, (∀ z, φ (σ w z) = φ z) → w = 1) :
    ∃ x : S, φ x ≠ 0 ∧ ∀ w ≠ 1, φ (σ w x) = 0 := by
  classical
  have h (w : W) : ∃ x : S, φ x ≠ 0 ∧ (w ≠ 1 → φ (σ w x) = 0) := by
    by_cases hw : w = 1
    · exact ⟨1,by rw [map_one]; exact one_ne_zero,fun hn => (hn hw).elim⟩
    obtain ⟨z,hz⟩ := not_forall.mp (mt (free w) hw)
    refine ⟨z - algebraMap k S (φ (σ w z)),?_,fun _ => ?_⟩
    · rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
      exact sub_ne_zero.mpr (Ne.symm hz)
    · rw [map_sub,base,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  choose x hx hy using h
  refine ⟨∏ w, x w,?_,fun w hw => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hx w
  · rw [map_prod,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (hy w hw)

variable [IsDomain T]

theorem clear (ne : algebraMap R T d ≠ 0) (hs : Function.Surjective (overMap d f))
    (z : T) : ∃ (m : ℕ) (y : S), f y = (algebraMap R T d)^m * z := by
  obtain ⟨x,hx⟩ := hs (algebraMap T (Over T d) z)
  obtain ⟨m,y,hy⟩ := Away.surj (algebraMap R S d) x
  have h := congrArg (overMap d f) hy
  rw [map_mul,hx,map_pow,overMap_apply,overMap_apply,f.commutes,mul_comm] at h
  refine ⟨m,y,IsLocalization.injective (Over T d) (powers_le_nonZeroDivisors_of_noZeroDivisors ne) ?_⟩
  rw [map_mul,map_pow,h]

include hd in
theorem nonzero (base : ∀ (w : W) a, σ w (algebraMap k S a) = algebraMap k S a)
    (free : ∀ w, (∀ z, φ (σ w z) = φ z) → w = 1)
    (ne : algebraMap R T d ≠ 0) (hs : Function.Surjective (overMap d f))
    (t : T →ₗ[R] R) (z : T) (hz : φ (algebraMap R S (t z)) ≠ 0)
    (he : ∀ a, φ (algebraMap R S (t (f a * z))) = φ a * φ (algebraMap R S (t z)))
    {n : ℕ} {a : S}
    (p : Rigid.Represents σ (t.comp f.toLinearMap) (algebraMap R S d ^ n) a) :
    φ a ≠ 0 := by
  obtain ⟨x,hx,hw⟩ := isolate σ φ base free
  obtain ⟨m,y,hy⟩ := clear d f ne hs z
  have h₁ : φ (algebraMap R S (t (f (x*y)))) ≠ 0 := by
    rw [show f (x*y) = f (x * algebraMap R S d ^ m) * z by
      rw [map_mul,hy,map_mul,map_pow,f.commutes,mul_assoc],he,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero hx (pow_ne_zero _ hd)) hz
  have hh := congrArg φ (p.sum (x*y))
  rw [map_sum,map_mul,map_pow] at hh
  intro ha
  apply (mul_ne_zero (pow_ne_zero n hd) h₁)
  refine hh.symm.trans (Finset.sum_eq_zero fun w _ => ?_)
  by_cases h : w = 1
  · subst w
    rw [map_one]
    change φ (a * (x * y)) = 0
    rw [map_mul,ha,zero_mul]
  rw [map_mul,map_mul,map_mul,map_mul,hw w h,zero_mul,mul_zero]

end
end Commuting.Pointwise
