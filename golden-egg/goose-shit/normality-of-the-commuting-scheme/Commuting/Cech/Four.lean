import Commuting.Cech.Three

namespace Commuting
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
universe u

/-- A window in cohomological degrees -2,-1,0,1. -/
structure Four (k : Type u) [CommRing k] where
  a : ModuleCat.{u} k
  b : ModuleCat.{u} k
  c : ModuleCat.{u} k
  d : ModuleCat.{u} k
  f : a ⟶ b
  g : b ⟶ c
  h : c ⟶ d
  fg : f ≫ g = 0
  gh : g ≫ h = 0

namespace Four
variable {k : Type u} [CommRing k] (S : Four k)

def term (i : ℤ) : ModuleCat.{u} k :=
  if i = -2 then S.a else if i = -1 then S.b else if i = 0 then S.c
  else if i = 1 then S.d else ModuleCat.of k PUnit

def boundary (i j : ℤ) : S.term i ⟶ S.term j :=
  if he : i = -2 ∧ j = -1 then by rw [he.1,he.2]; exact S.f
  else if he : i = -1 ∧ j = 0 then by rw [he.1,he.2]; exact S.g
  else if he : i = 0 ∧ j = 1 then by rw [he.1,he.2]; exact S.h
  else 0

def complex : Koszul.Complex k where
  X := S.term
  d := S.boundary
  shape := by
    intro i j hi
    change ¬i + 1 = j at hi
    unfold boundary
    split_ifs <;> first | rfl | omega
  d_comp_d' := by
    intro i j l hij hjl
    change i + 1 = j at hij
    change j + 1 = l at hjl
    by_cases hn : j = -1
    · have hi : i = -2 := by omega
      have hl : l = 0 := by omega
      subst i j l
      exact S.fg
    by_cases hm : j = 0
    · have hi : i = -1 := by omega
      have hl : l = 1 := by omega
      subst i j l
      exact S.gh
    by_cases hp : j = 1
    · have h₀ : S.boundary j l = 0 := by unfold boundary; split_ifs <;> first | rfl | omega
      rw [h₀,comp_zero]
    have h₀ : S.boundary i j = 0 := by unfold boundary; split_ifs <;> first | rfl | omega
    rw [h₀,zero_comp]

def first : ShortComplex (ModuleCat.{u} k) := ShortComplex.mk S.f S.g S.fg
def last : ShortComplex (ModuleCat.{u} k) := ShortComplex.mk S.g S.h S.gh

def negShort : S.complex.sc' (-2) (-1) 0 ≅ S.first :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)

def zeroShort : S.complex.sc' (-1) 0 1 ≅ S.last :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
    (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)

def negIso : S.complex.homology (-1) ≅ S.first.homology :=
  (homologyFunctorIso' (ModuleCat.{u} k) (ComplexShape.up ℤ) (-2) (-1) 0
    (by simp) (by simp)).app S.complex ≪≫
    (ShortComplex.homologyFunctor (ModuleCat.{u} k)).mapIso S.negShort

def zeroIso : S.complex.homology 0 ≅ S.last.homology :=
  (homologyFunctorIso' (ModuleCat.{u} k) (ComplexShape.up ℤ) (-1) 0 1
    (by simp) (by simp)).app S.complex ≪≫
    (ShortComplex.homologyFunctor (ModuleCat.{u} k)).mapIso S.zeroShort

theorem vanish (hf : Function.Injective S.f) (hh : Function.Surjective S.h)
    (i : ℤ) (hn : i ≠ -1) (hi : i ≠ 0) : IsZero (S.complex.homology i) := by
  rw [← exactAt_iff_isZero_homology]
  by_cases ht : i = -2
  · subst i
    rw [exactAt_iff' _ (-3) (-2) (-1) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨0,?_⟩
    rw [map_zero]
    exact hf ((map_zero _).trans hx.symm)
  by_cases hp : i = 1
  · subst i
    rw [exactAt_iff' _ 0 1 2 (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro x _
    exact hh x
  have h : IsZero (S.complex.X i) := by
    change IsZero (S.term i)
    rw [term,if_neg ht,if_neg hn,if_neg hi,if_neg hp]
    exact ModuleCat.isZero_of_subsingleton _
  rw [exactAt_iff,ShortComplex.moduleCat_exact_iff]
  intro x _
  have h' : Subsingleton (S.complex.X i) := ModuleCat.subsingleton_of_isZero h
  exact ⟨0,h'.elim _ _⟩

end Four
end
end Commuting
