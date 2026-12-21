import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Degree extraction, including the case of a nonreduced source. -/
namespace Commuting
open DirectSum
noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B]
variable (D : ℕ → AddSubgroup A) (E : ℕ → AddSubgroup B)
  [GradedRing D] [GradedRing E]

def component (i : ℕ) : A →+ A where
  toFun a := decompose D a i
  map_zero' := by simp
  map_add' a b := by simp

def diagonal (t : B →+ A) : B →+ A :=
  (DirectSum.toAddMonoid (fun i => ((component D i).comp t).comp
    (E i).subtype)).comp (decomposeAddEquiv E).toAddMonoidHom

theorem diagonal_apply (t : B →+ A) {j : ℕ} {x : B} (hx : x ∈ E j) :
    diagonal D E t x = component D j (t x) := by
  change DirectSum.toAddMonoid _ (decompose E x) = _
  rw [decompose_of_mem E hx, toAddMonoid_of]
  rfl

variable [Algebra A B]
/-- The diagonal of an ungraded linear map is linear. -/
def degreeZero (t : B →ₗ[A] A)
    (graded : ∀ i a, a ∈ D i → algebraMap A B a ∈ E i) : B →ₗ[A] A where
  __ := diagonal D E t.toAddMonoidHom
  map_smul' := by
    intro a b
    change diagonal D E t.toAddMonoidHom (a • b) = a • diagonal D E t.toAddMonoidHom b
    induction a using DirectSum.Decomposition.inductionOn D with
    | zero => simp
    | add a a' ha ha' => simp only [add_smul, map_add, ha, ha']
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn E with
      | zero => simp
      | add b b' hb hb' => simp only [smul_add, map_add, hb, hb']
      | @homogeneous j b =>
        have hab : (a : A) • (b : B) ∈ E (i+j) := by
          rw [Algebra.smul_def]
          exact SetLike.GradedMul.mul_mem (graded i a a.property) b.property
        rw [diagonal_apply D E _ hab, diagonal_apply D E _ b.property]
        change component D (i+j) (t ((a : A) • (b : B))) = (a : A) • component D j (t b)
        rw [map_smul, smul_eq_mul, smul_eq_mul]
        exact coe_decompose_mul_add_of_left_mem D a.property

theorem splitting (t : B →ₗ[A] A)
    (graded : ∀ i a, a ∈ D i → algebraMap A B a ∈ E i)
    (unit : IsUnit (component D 0 (t 1))) :
    ∃ p : B →ₗ[A] A, Function.LeftInverse p (algebraMap A B) := by
  obtain ⟨u, hu⟩ := unit
  let q := degreeZero D E t graded
  have hq : q 1 = (u : A) := by
    rw [hu]
    exact diagonal_apply D E t.toAddMonoidHom (SetLike.GradedOne.one_mem (A := E))
  refine ⟨(↑(u⁻¹) : A) • q, fun a => ?_⟩
  change (↑(u⁻¹) : A) * q (algebraMap A B a) = a
  rw [show algebraMap A B a = a • (1 : B) by simp [Algebra.smul_def],
      map_smul, smul_eq_mul, hq, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul]

/-- Linearity over the polynomial ring descends through its quotient. -/
def descend {R : Type*} [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] (surj : Function.Surjective (algebraMap R A))
    (t : B →ₗ[R] A) : B →ₗ[A] A where
  __ := t.toAddMonoidHom
  map_smul' := by
    intro a b
    obtain ⟨r, rfl⟩ := surj a
    change t (algebraMap R A r • b) = algebraMap R A r * t b
    rw [algebraMap_smul, map_smul, ← Algebra.smul_def]
end
end Commuting
