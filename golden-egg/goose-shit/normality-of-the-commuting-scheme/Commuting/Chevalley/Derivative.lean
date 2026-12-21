import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! A purely algebraic tangent criterion for Zariski density. -/
namespace Commuting.Density
open MvPolynomial
noncomputable section
variable {k ι : Type*} [Field k]

theorem euler_coeff (p : MvPolynomial ι k) (m : ι →₀ ℕ) (i : ι) :
    coeff m (X i * pderiv i p) = (m i : k) * coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial,nsmul_eq_mul]
    by_cases h : n = m <;> simp [h]
  | add p q hp hq => rw [map_add,mul_add,coeff_add,hp,hq,coeff_add,mul_add]

theorem lowers (p : MvPolynomial ι k) (i : ι) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have e : (X i * pderiv i p).totalDegree ≤ p.totalDegree := by
    apply totalDegree_le_of_support_subset
    intro m hm
    rw [mem_support_iff,euler_coeff] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  rw [totalDegree_mul_of_isDomain (X_ne_zero i) h,totalDegree_X,add_comm] at e
  exact e

theorem constant [CharZero k] {p : MvPolynomial ι k} (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext m
  rw [coeff_C]
  by_cases e : 0 = m
  · simp [← e]
  rw [if_neg e]
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp (Ne.symm e)
  change m i ≠ 0 at hi
  have q := (euler_coeff p m i).symm
  rw [h,mul_zero,coeff_zero] at q
  exact (mul_eq_zero.mp q).resolve_left (Nat.cast_ne_zero.mpr hi)

variable [Fintype ι]

def differential (x : ι → k) (p : MvPolynomial ι k) : (ι → k) →ₗ[k] k where
  toFun v := ∑ i, aeval x (pderiv i p) * v i
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum,mul_left_comm]

omit [Fintype ι] in
theorem eval_curve (f : ι → Polynomial k) (p : MvPolynomial ι k) (a : k) :
    (aeval f p).eval a = aeval (fun i => (f i).eval a) p := by
  have h : (Polynomial.aeval a).comp (aeval f) = aeval (fun i => (f i).eval a) := by
    ext i
    simp
  simpa using DFunLike.congr_fun h p

theorem chain (f : ι → Polynomial k) (p : MvPolynomial ι k) :
    Polynomial.derivative (aeval f p) =
      ∑ i, aeval f (pderiv i p) * Polynomial.derivative (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul,aeval_X,Polynomial.derivative_mul,hp,Finset.sum_mul]
    simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm,map_zero,mul_zero,zero_mul]
      · simp

theorem derivative_zero (p : MvPolynomial ι k) {x v : ι → k} (f : ι → Polynomial k)
    (hx : ∀ i, (f i).eval 0 = x i) (hv : ∀ i, (Polynomial.derivative (f i)).eval 0 = v i)
    (h : aeval f p = 0) : differential x p v = 0 := by
  have eq := congrArg (fun q => (Polynomial.derivative q).eval 0) h
  dsimp only at eq
  rw [chain,Polynomial.eval_finset_sum,map_zero,Polynomial.eval_zero] at eq
  simpa only [differential,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_mul,eval_curve,hx,hv] using eq

theorem dense [CharZero k] (U : Set (ι → k)) (hne : U.Nonempty)
    (tangent : ∀ p : MvPolynomial ι k, (∀ x ∈ U, aeval x p = 0) →
        ∀ x ∈ U, ∀ v, differential x p v = 0)
    (p : MvPolynomial ι k) (h : ∀ x ∈ U, aeval x p = 0) : p = 0 := by
  classical
  induction p using WellFounded.induction (measure (fun q : MvPolynomial ι k => q.totalDegree)).wf with
  | h p ih =>
    have eq : ∀ i, pderiv i p = 0 := by
      intro i
      by_contra hn
      apply hn
      apply ih _ (lowers p i hn)
      intro x hx
      simpa [differential,Pi.single_apply] using tangent p h x hx (Pi.single i 1)
    obtain ⟨x,hx⟩ := hne
    specialize h x hx
    rw [constant eq,aeval_C,Algebra.algebraMap_self_apply] at h
    rw [constant eq,h,map_zero]

end
end Commuting.Density
