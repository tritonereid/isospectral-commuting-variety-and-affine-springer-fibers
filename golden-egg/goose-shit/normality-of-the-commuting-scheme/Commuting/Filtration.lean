import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace Commuting
noncomputable section
variable {C : Type*} [Category C] [Abelian C]

/-- Gi 4.5.3 after affine derived sections of Theorem 4.5.2. -/
theorem gi453_vanish {N : CochainComplex C ℤ} {X : C} (q : N ⟶ (single C (ComplexShape.up ℤ) 0).obj X)
    [QuasiIso q] (i : ℤ) (hi : i ≠ 0) : IsZero (N.homology i) :=
  (isZero_single_obj_homology _ 0 X i hi).of_iso (isoOfQuasiIsoAt q i)

def gi453_zero {N : CochainComplex C ℤ} {X : C} (q : N ⟶ (single C (ComplexShape.up ℤ) 0).obj X)
    [QuasiIso q] : N.homology 0 ≅ X :=
  isoOfQuasiIsoAt q 0 ≪≫ singleObjHomologySelfIso _ 0 X

/-- Filtration after a choice of complex computing derived sections.
The joint projections describe the copies indexed by a basis of Λʲt*. -/
structure FlagFiltration (N : CochainComplex C ℤ) where
  J : ℕ → CochainComplex C ℤ
  Q : ℕ → CochainComplex C ℤ
  inc : ∀ j, J (j+1) ⟶ J j
  proj : ∀ j, J j ⟶ Q j
  zero : ∀ j, inc j ≫ proj j = 0
  exact : ∀ j, (ShortComplex.mk _ _ (zero j)).ShortExact
  bottom : Q 0 ≅ N
  rank : ℕ
  ends : ∀ i, IsZero ((J (rank+1)).homology i)
  count : ℕ → ℕ
  coord : ∀ j i, Fin (count j) → ((Q j).homology i ⟶ N.homology (i + j))
  detect : ∀ j i {Z : C} (f : Z ⟶ (Q j).homology i),
    (∀ s, f ≫ coord j i s = 0) → f = 0

namespace FlagFiltration
variable {N : CochainComplex C ℤ} (F : FlagFiltration (C := C) N)
theorem vanish (h : ∀ i : ℤ, i ≠ 0 → IsZero (N.homology i))
    (i : ℤ) (hi : 0 ≤ i) : IsZero ((F.J 1).homology i) := by
  suffices ∀ m : ℕ, ∀ j : ℕ, 0 < j → j + m = F.rank + 1 →
      IsZero ((F.J j).homology i) by
    exact this F.rank 1 (by omega) (by omega)
  intro m
  induction m with
  | zero =>
    intro j _ hj
    rw [Nat.add_zero] at hj
    rw [hj]
    exact F.ends i
  | succ m ih =>
    intro j hj he
    have prev := ih (j+1) (by omega) (by omega)
    apply ((F.exact j).homology_exact₂ i).isZero_X₂
    · exact prev.eq_of_src _ _
    · apply F.detect j i
      intro s
      exact (h (i+j) (by omega)).eq_of_tgt _ _

theorem iso_proj (h : ∀ i : ℤ, i ≠ 0 → IsZero (N.homology i)) :
    IsIso (homologyMap (F.proj 0) 0) := by
  haveI : Mono (homologyMap (F.proj 0) 0) :=
    ((F.exact 0).homology_exact₂ 0).mono_g ((F.vanish h 0 le_rfl).eq_of_src _ _)
  haveI : Epi (homologyMap (F.proj 0) 0) :=
    ((F.exact 0).homology_exact₃ 0 1 rfl).epi_f ((F.vanish h 1 (by decide)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Lemma 1, underlying cohomology objects. -/
def lemmaOne {X : C} (q : N ⟶ (single C (ComplexShape.up ℤ) 0).obj X) [QuasiIso q] :
    (F.J 0).homology 0 ≅ X := by
  letI := F.iso_proj (gi453_vanish q)
  exact asIso (homologyMap (F.proj 0) 0) ≪≫
    (homologyFunctor C (ComplexShape.up ℤ) 0).mapIso F.bottom ≪≫ gi453_zero q

end FlagFiltration
end
end Commuting
