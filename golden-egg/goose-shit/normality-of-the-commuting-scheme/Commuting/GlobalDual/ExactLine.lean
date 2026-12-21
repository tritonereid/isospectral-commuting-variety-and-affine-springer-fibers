import Commuting.GlobalDual.ShiftLine
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! Exactness of derived morphisms to a fixed line, at a short
exact sequence of arbitrary cochain complexes. -/
namespace Commuting.GlobalDual
open CategoryTheory DerivedCategory Pretriangulated
noncomputable section
universe u v
section
variable {D : Type*} [Category D] [Preadditive D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] [Limits.HasZeroObject D] [Pretriangulated D]

theorem triangular_bijective (T : Triangle D) (h : T ∈ distTriang D) (V : D)
    (h₀ : Subsingleton (T.obj₃ ⟶ V)) (h₁ : Subsingleton (T.obj₃⟦(-1 : ℤ)⟧ ⟶ V)) :
    Function.Bijective (fun x : T.obj₂ ⟶ V => T.mor₁ ≫ x) := by
  constructor
  · intro x y hxy
    obtain ⟨z,hz⟩ := T.yoneda_exact₂ h (x-y)
      (by rw [Preadditive.comp_sub,sub_eq_zero]; exact hxy)
    rw [h₀.elim z 0,Limits.comp_zero] at hz
    exact sub_eq_zero.mp hz
  · intro x
    obtain ⟨z,hz⟩ := T.invRotate.yoneda_exact₂
      (inv_rot_of_distTriang _ h) x (h₁.elim _ _)
    exact ⟨z,hz.symm⟩

end
variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]

theorem ses_bijective {S : ShortComplex (Koszul.Complex A)} (h : S.ShortExact) (i : ℤ)
    (h₀ : Subsingleton (ToLine S.X₃ i)) (h₁ : Subsingleton (ToLine S.X₃ (i-1))) :
    Function.Bijective (fun x : ToLine S.X₂ i => Q.map S.f ≫ x) :=
  triangular_bijective _ (triangleOfSES_distinguished h) (LineObj A i) h₀
    (shifted_zero _ (-1) h₁ (by omega))

theorem copies_zero {B N : Koszul.Complex A} {r i : ℤ} {m : ℕ}
    (p : Fin m → (B ⟶ N⟦r⟧)) (a : Fin m → (N⟦r⟧ ⟶ B))
    (h : (∑ j, p j ≫ a j) = 𝟙 B) (hv : Subsingleton (ToLine N (r+i))) :
    Subsingleton (ToLine B i) := by
  have hn := shifted_zero _ r hv (d := i) rfl
  let E := (Q.commShiftIso r).app N
  have hz (f : ToLine B i) : f = 0 := by
    have hh : Q.map (𝟙 B) ≫ f = 0 := by
      rw [← h,Q.map_sum,Preadditive.sum_comp]
      apply Finset.sum_eq_zero
      intro j _
      have h' : Q.map (a j) ≫ f = 0 := by
        apply (cancel_epi E.inv).mp
        exact hn.elim _ _
      rw [Q.map_comp,Category.assoc,h',Limits.comp_zero]
    rwa [Q.map_id,Category.id_comp] at hh
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end
end Commuting.GlobalDual
