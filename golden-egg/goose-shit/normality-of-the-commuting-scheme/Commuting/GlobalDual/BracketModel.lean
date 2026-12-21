import Commuting.GlobalDual.ExteriorBasis
import Commuting.GlobalDual.Volume
import Commuting.GlobalDual.Reflect
import Mathlib.Algebra.Homology.Embedding.Extend

/-! The actual bracket complex, in cohomological degrees, as a
source of restriction maps. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Exterior
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L)

abbrev Kg : Koszul.Complex (Ambient ι k) :=
  (bracketComplex e).extend ComplexShape.embeddingDownNat

def wedgeIso (n : ℕ) : (Kg e).X (-(n:ℤ)) ≅ ModuleCat.of (Ambient ι k) (Wedge ι k n) :=
  (bracketComplex e).extendXIso ComplexShape.embeddingDownNat (i := n) (by simp)

def wedgeIn (n : ℕ) : Wedge ι k n →ₗ[Ambient ι k] low (Kg e) n := (wedgeIso e n).inv.hom

theorem wedge_comm (n : ℕ) (v : Wedge ι k (n+1)) :
    δ (Kg e) n (wedgeIn e (n+1) v) =
      wedgeIn e n (differential (dMinusOne e) n v) := by
  have he : (wedgeIso e (n+1)).inv ≫ (Kg e).d (-(↑(n+1) : ℤ)) (-↑n) =
      (bracketComplex e).d (n+1) n ≫ (wedgeIso e n).inv := by
    rw [extend_d_eq _ _ (i := n+1) (j := n) (by simp) (by simp)]
    exact Iso.inv_hom_id_assoc _ _
  rw [show (bracketComplex e).d (n+1) n = delta (dMinusOne e) n from ChainComplex.of_d _ _ _ _] at he
  exact ConcreteCategory.congr_hom he v

theorem kg_zero (i : ℤ) (hi : 0 < i) : Subsingleton ((Kg e).X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply isZero_extend_X
  intro n
  simp
  omega

theorem kg_projective (i : ℤ) : Module.Projective (Ambient ι k) ((Kg e).X i) := by
  classical
  by_cases hi : 0 < i
  · letI := kg_zero e i hi
    exact ⟨0,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨(-i).toNat,by omega⟩
  letI := wedge_projective (coeffBasis ι k) n
  exact Module.Projective.of_equiv (wedgeIso e n).symm.toLinearEquiv

variable {e} {Y Z : Koszul.Complex (Ambient ι k)} (f : Kg e ⟶ Y)

def asRestriction : Restriction e Y where
  f n := (f.f _).hom.comp (wedgeIn e n)
  zero v := by
    have he : (Kg e).d 0 1 (wedgeIn e 0 v) = 0 :=
      @Subsingleton.elim _ (kg_zero e 1 (by decide)) _ _
    have h := ConcreteCategory.congr_hom (f.comm 0 1) (wedgeIn e 0 v)
    change _ = f.f 1 ((Kg e).d 0 1 (wedgeIn e 0 v)) at h
    rw [he,map_zero] at h
    exact h
  comm n v := by
    change Y.d _ _ (f.f _ (wedgeIn e _ v)) = f.f _ (wedgeIn e n _)
    rw [← wedge_comm]
    exact ConcreteCategory.congr_hom (f.comm _ _) (wedgeIn e _ v)

theorem lift_bracket (y : Y ⟶ Z) [QuasiIso y] (r : Kg e ⟶ Z) :
    ∃ s : Kg e ⟶ Y, Nonempty (Homotopy (s ≫ y) r) :=
  lift_homotopy (kg_projective e) ⟨1,fun i hi => kg_zero e i (by omega)⟩ y r

end
end Commuting.GlobalDual
