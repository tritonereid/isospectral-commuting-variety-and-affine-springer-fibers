import Commuting.Koszul
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Commuting.Three
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
universe u
variable {k : Type u} [CommRing k] (S : ShortComplex (ModuleCat.{u} k))

def term (i : ℤ) : ModuleCat.{u} k :=
  if i = -1 then S.X₁ else if i = 0 then S.X₂ else if i = 1 then S.X₃ else ModuleCat.of k PUnit

def boundary (i j : ℤ) : term S i ⟶ term S j :=
  if h : i = -1 ∧ j = 0 then by rw [h.1,h.2]; exact S.f
  else if h : i = 0 ∧ j = 1 then by rw [h.1,h.2]; exact S.g
  else 0

/-- Place a short complex in degrees -1, 0 and 1. -/
def complex : Koszul.Complex k where
  X := term S
  d := boundary S
  shape := by
    intro i j h
    change ¬i + 1 = j at h
    unfold boundary
    split_ifs <;> first | rfl | omega
  d_comp_d' := by
    intro i j l hij hjl
    change i + 1 = j at hij
    change j + 1 = l at hjl
    by_cases h : j = 0
    · have hi : i = -1 := by omega
      have hl : l = 1 := by omega
      subst i j l
      exact S.zero
    by_cases h' : j = 1
    · have h₀ : boundary S j l = 0 := by unfold boundary; split_ifs <;> first | rfl | omega
      rw [h₀,comp_zero]
    have h₀ : boundary S i j = 0 := by unfold boundary; split_ifs <;> first | rfl | omega
    rw [h₀,zero_comp]

def mid : (complex S).sc' (-1) 0 1 ≅ S :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)

def middle : (complex S).homology 0 ≅ S.homology :=
  (homologyFunctorIso' (ModuleCat.{u} k) (ComplexShape.up ℤ) (-1) 0 1
    (by simp) (by simp)).app (complex S) ≪≫
    (ShortComplex.homologyFunctor (ModuleCat.{u} k)).mapIso (mid S)

theorem vanish (h₁ : Function.Injective S.f) (h₃ : Function.Surjective S.g)
    (i : ℤ) (hi : i ≠ 0) : IsZero ((complex S).homology i) := by
  rw [← exactAt_iff_isZero_homology]
  by_cases hn : i = -1
  · subst i
    rw [exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨0,?_⟩
    rw [map_zero]
    exact h₁ ((map_zero _).trans hx.symm)
  by_cases hp : i = 1
  · subst i
    rw [exactAt_iff' _ 0 1 2 (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro x _
    exact h₃ x
  have h : IsZero ((complex S).X i) := by
    change IsZero (term S i)
    rw [term,if_neg hn,if_neg hi,if_neg hp]
    exact ModuleCat.isZero_of_subsingleton _
  rw [exactAt_iff,ShortComplex.moduleCat_exact_iff]
  intro x _
  have h' : Subsingleton ((complex S).X i) := ModuleCat.subsingleton_of_isZero h
  exact ⟨0,h'.elim _ _⟩
end
end Commuting.Three
