import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Page 3. Taking a diagonal component is linear over the full
bigraded source ring, even when that ring has nilpotents. -/
namespace Commuting.V2
open DirectSum
noncomputable section
variable {I A B : Type*} [AddMonoid I] [DecidableEq I] [CommRing A] [CommRing B] [Algebra A B]
    (D : I → AddSubgroup A) (E : I → AddSubgroup B) [GradedRing D] [GradedRing E]

def proj (i : I) : A →+ A where
  toFun a := decompose D a i
  map_zero' := by simp
  map_add' _ _ := by simp

def diag (t : B →ₗ[A] A) : B →+ A :=
  (DirectSum.toAddMonoid (fun i => ((proj D i).comp t.toAddMonoidHom).comp
    (E i).subtype)).comp (decomposeAddEquiv E).toAddMonoidHom

theorem diag_apply (t : B →ₗ[A] A) {j : I} {x : B} (hx : x ∈ E j) :
    diag D E t x = proj D j (t x) := by
  change DirectSum.toAddMonoid _ (decompose E x) = _
  rw [decompose_of_mem E hx,toAddMonoid_of]
  rfl

variable [IsLeftCancelAdd I] (graded : ∀ i a, a ∈ D i → algebraMap A B a ∈ E i)

def tauZero (t : B →ₗ[A] A) (graded : ∀ i a, a ∈ D i → algebraMap A B a ∈ E i) :
    B →ₗ[A] A where
  __ := diag D E t
  map_smul' := by
    intro a b
    change diag D E t (a • b) = a • diag D E t b
    induction a using DirectSum.Decomposition.inductionOn D with
    | zero => simp
    | add x y hx hy => rw [add_smul,map_add,hx,hy,add_smul]
    | @homogeneous i x =>
      induction b using DirectSum.Decomposition.inductionOn E with
      | zero => simp
      | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]
      | @homogeneous j y =>
        have h : (x : A) • (y : B) ∈ E (i+j) := by
          rw [Algebra.smul_def]
          exact SetLike.GradedMul.mul_mem (graded i x x.property) y.property
        rw [diag_apply D E t h,diag_apply D E t y.property,map_smul,smul_eq_mul,smul_eq_mul]
        letI : AddLeftCancelMonoid I := .mk
        exact coe_decompose_mul_add_of_left_mem D x.property

theorem tauZero_apply (t : B →ₗ[A] A) {j : I} {x : B} (hx : x ∈ E j) :
    tauZero D E t graded x = proj D j (t x) := diag_apply D E t hx

theorem tauZero_unit (t : B →ₗ[A] A) (a : A) :
    tauZero D E t graded (algebraMap A B a) = proj D 0 (t 1) * a := by
  rw [show algebraMap A B a = a • (1 : B) by simp [Algebra.smul_def],
    map_smul,smul_eq_mul,tauZero_apply D E graded t (SetLike.GradedOne.one_mem (A := E)),mul_comm]

end
end Commuting.V2
