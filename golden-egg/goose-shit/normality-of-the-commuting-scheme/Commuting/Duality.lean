import Commuting.Filtration
import Commuting.Koszul
import Commuting.Grading

namespace Commuting
open CategoryTheory HomologicalComplex
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C]

/-- Perfect pairings are recorded as the induced self-duality isomorphisms. -/
structure Paired (D : Cᵒᵖ ⥤ C) where
  obj : C
  pairing : obj ≅ D.obj (Opposite.op obj)

namespace Paired
variable {D : Cᵒᵖ ⥤ C} (X Y : Paired D)

def transpose (ρ : X.obj ⟶ Y.obj) : Y.obj ⟶ X.obj :=
  Y.pairing.hom ≫ D.map ρ.op ≫ X.pairing.inv

instance transpose_iso (ρ : X.obj ⟶ Y.obj) [IsIso ρ] :
    IsIso (X.transpose Y ρ) := by
  unfold transpose
  infer_instance

variable {R : Type w} [CommRing R]

/-- The component transpose is an automorphism after the sheet
identifications. Q sends quasi-isomorphisms to isomorphisms. -/
def sheetIso (Q : Koszul.Complex R ⥤ C)
    (localizes : ∀ {K L} (f : K ⟶ L), QuasiIso f → IsIso (Q.map f))
    {K L : Koszul.Complex R} (f : K ⟶ L) (h : Koszul.Eliminate f)
    (a : X.obj ≅ Q.obj K) (b : Y.obj ≅ Q.obj L) : Y.obj ≅ X.obj := by
  letI := localizes f h.quasiIso
  exact asIso (X.transpose Y (a.hom ≫ Q.map f ≫ b.inv))

variable {A B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {N : Koszul.Complex R} (F : FlagFiltration N)
  (q : N ⟶ (single (ModuleCat.{w} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R B))
  [QuasiIso q] (H : C ⥤ ModuleCat.{w} R)
  (left : H.obj X.obj ≅ ModuleCat.of R A)
  (right : H.obj Y.obj ≅ (F.J 0).homology 0)
include q left right in
/-- The polynomial-linear transpose on degree zero from the two pairings
and the affine comparison of Gi 4.5.2. -/
def tau (ρ : X.obj ⟶ Y.obj) : B →ₗ[R] A :=
  ((right ≪≫ F.lemmaOne q).inv ≫ H.map (X.transpose Y ρ) ≫ left.hom).hom

end Paired

/-- A linear automorphism on a split sheet is multiplication by a unit. -/
theorem sheet_unit {R : Type*} [CommRing R] (e : R ≃ₗ[R] R) :
    IsUnit (e 1) ∧ ∀ x, e x = e 1 * x := by
  have he : ∀ x, e x = e 1 * x := by
    intro x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact ⟨isUnit_of_mul_eq_one _ (e.symm 1) ((he _).symm.trans (e.apply_symm_apply 1)),he⟩
end
end Commuting
