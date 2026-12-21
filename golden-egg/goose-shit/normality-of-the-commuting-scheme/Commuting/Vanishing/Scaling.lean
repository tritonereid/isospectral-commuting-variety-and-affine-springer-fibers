import Commuting.Extraction

/-! A homogeneous support test.  One dilation by the integer 2
suffices.  Variables of weight 0 are allowed, so this also applies to
the zero fibre in only one of the two commuting coordinates. -/
namespace Commuting.Vanishing
open MvPolynomial DirectSum
noncomputable section
variable {k σ : Type*} [Field k] (w : σ → ℕ)

def dilate (t : k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval (fun i => C (t ^ w i) * X i)

@[simp]
theorem dilate_X (t : k) (i : σ) : dilate w t (X i) = C (t ^ w i) * X i := aeval_X _ _

theorem dilate_mul (t u : k) :
    (dilate w t).comp (dilate w u) = dilate w (t*u) := by
  ext i : 1
  rw [AlgHom.comp_apply,dilate_X,dilate_X,map_mul,dilate_X,dilate,aeval_C]
  simp only [mul_pow,map_mul]
  ac_rfl

theorem dilate_one : dilate w (1 : k) = AlgHom.id k _ := by
  ext i : 1
  simp

def action (t : kˣ) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k where
  __ := dilate w (t : k)
  invFun := dilate w (t⁻¹ : kˣ).val
  left_inv p := by
    change ((dilate w _).comp (dilate w _)) p = _
    rw [dilate_mul,Units.inv_mul,dilate_one]; rfl
  right_inv p := by
    change ((dilate w _).comp (dilate w _)) p = _
    rw [dilate_mul,Units.mul_inv,dilate_one]; rfl

theorem on_weight (t : k) {p : MvPolynomial σ k} {i : ℕ} (hp : IsWeightedHomogeneous w p i) :
    dilate w t p = (t^i) • p := by
  rw [Algebra.smul_def]
  refine Commuting.eval_weight hp _ _ ?_
  intro d hd
  rw [← hd,Finsupp.weight_apply,Finsupp.sum,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [smul_eq_mul,mul_comm,pow_mul]

local instance : GradedAlgebra (weightedHomogeneousSubmodule k w) :=
  weightedGradedAlgebra k w

variable [CharZero k]

theorem extract_zero (V : Ideal (MvPolynomial σ k))
    (stable : ∀ a ∈ V, dilate w (2 : k) a ∈ V) (p : MvPolynomial σ k) (hp : p ∈ V) :
    dilate w (0 : k) p ∈ V := by
  classical
  let d := decompose (weightedHomogeneousSubmodule k w) p
  let f := fun n => (d n : MvPolynomial σ k)
  let s := insert 0 d.support
  have hs : f 0 + ∑ i ∈ s.erase 0, f i = p := by
    rw [Finset.add_sum_erase _ f (show 0 ∈ s from Finset.mem_insert_self ..)]
    rw [show ∑ i ∈ s, f i = ∑ i ∈ d.support, f i from ?_]
    · exact sum_support_decompose _ _
    refine (Finset.sum_subset (Finset.subset_insert ..) ?_).symm
    intro i _ hi
    exact congrArg Subtype.val (show d i = 0 from DFinsupp.notMem_support_iff.mp hi)
  have wf (i : ℕ) (t : k) : dilate w t (f i) = t ^ i • f i := on_weight w _ (d i).property
  have z : dilate w (0 : k) p = f 0 := by
    rw [← hs,map_add,map_sum,wf,Finset.sum_eq_zero (fun i hi => ?_)]
    · simp
    rw [wf,zero_pow (Finset.mem_erase.mp hi).1,zero_smul]
  rw [z]
  apply Commuting.extract (action w (two k)) (V.restrictScalars k) stable (s.erase 0)
    (fun n => (two k : k)^n)
    (fun i hi h' => (Finset.mem_erase.mp hi).1
      (two_injective (k := k) (h'.trans (pow_zero _).symm))) _
    (by
      change dilate w (2 : k) (f 0) = f 0
      rw [wf,pow_zero,one_smul]) f (fun i _ => wf i _)
  rw [hs]
  exact hp

end
end Commuting.Vanishing
