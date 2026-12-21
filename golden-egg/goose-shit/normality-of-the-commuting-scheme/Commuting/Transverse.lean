import Commuting.Independent
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! At a chosen flag, the normal component of the bracket is ad x
on the quotient.  Everything works over the ring of a split chart. -/
namespace Commuting.Flag
noncomputable section
variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (b : LieSubalgebra R L) (x : b)

abbrev Normal := L ⧸ b.toSubmodule

def adjoint : L →ₗ[R] L where
  toFun y := ⁅(x : L),y⁆
  map_add' := lie_add _
  map_smul' c y := lie_smul c _ y

def normalAd : Normal b →ₗ[R] Normal b :=
  Submodule.mapQ _ _ (adjoint b x) (fun _ h => b.lie_mem x.property h)

@[simp] theorem normalAd_mk (y : L) :
    normalAd b x (b.toSubmodule.mkQ y) = b.toSubmodule.mkQ ⁅(x:L),y⁆ := rfl

variable [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R (Normal b))
    (α : ι → Rˣ) (eigen : ∀ i, normalAd b x (e i) = (α i : R) • e i)

def rootMatrix (α : ι → Rˣ) : (Matrix ι ι R)ˣ where
  val := Matrix.diagonal (fun i => (α i : R))
  inv := Matrix.diagonal (fun i => (↑(α i)⁻¹ : R))
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

def matrix := LinearMap.toMatrix e e (normalAd b x)

include eigen in
theorem matrix_eq : matrix b x e = (rootMatrix α : Matrix ι ι R) := by
  ext i j
  change LinearMap.toMatrix e e _ i j = Matrix.diagonal (fun i => (α i : R)) i j
  rw [LinearMap.toMatrix_apply,eigen,map_smul,e.repr_self,Finsupp.smul_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

include e α eigen in
/-- A commuting partner of the regular semisimple entry already lies
in the Borel of the sheet. -/
theorem partner (y : L) (h : ⁅(x : L),y⁆ = 0) : y ∈ b := by
  let z := b.toSubmodule.mkQ y
  have hz : normalAd b x z = 0 := by rw [normalAd_mk,h,map_zero]
  have coords (j : ι) : e.repr z j * (α j : R) = 0 := by
    have h' := congrArg (fun t => e.repr t j) hz
    dsimp only at h'
    conv_lhs at h' => rw [← e.sum_repr z]
    simp only [map_sum,map_smul,eigen] at h'
    simpa [Finsupp.finset_sum_apply,Finsupp.single_apply]
      using h'
  have he : z = 0 := by
    apply e.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact (α i).isUnit.mul_left_eq_zero.mp (coords i)
  exact Submodule.Quotient.mk_eq_zero _ |>.mp he

def normalEquations : List (MvPolynomial ι R) :=
  (Finset.univ : Finset ι).toList.map (Koszul.transverse (matrix b x e))

include α eigen in
/-- Lemma 2 in the split Lie chart. The only restriction on the
remaining factor K(f) is termwise flatness. -/
theorem sheet (K : Koszul.Complex (MvPolynomial ι R))
    [∀ i, Module.Flat (MvPolynomial ι R) (K.X i)] :
    Ideal.span (Set.range (Koszul.transverse (matrix b x e))) =
      Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := ι))) ∧
    QuasiIso (Koszul.project K (normalEquations b x e)) := by
  unfold normalEquations
  rw [matrix_eq b x e α eigen]
  exact ⟨Koszul.transverse_ideal _,Koszul.sheet_quasi _ _⟩

end
end Commuting.Flag
