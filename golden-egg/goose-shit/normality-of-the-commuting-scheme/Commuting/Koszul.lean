import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Regular.IsSMulRegular

open CategoryTheory CategoryTheory.Limits CochainComplex
namespace Commuting.Koszul
noncomputable section
universe u
variable {R : Type u} [CommRing R]
abbrev Complex (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℤ

/-- Tensoring a complex with the one-equation Koszul complex, in cone convention. -/
def step (z : R) (K : Complex R) := mappingCone (z • 𝟙 K)

/-- Restriction to the zero locus of one equation, term by term. -/
def restrict (z : R) (K : Complex R) := cokernel (z • 𝟙 K)

def sequence (z : R) (K : Complex R) : ShortComplex (Complex R) :=
  ShortComplex.mk (z • 𝟙 K) (cokernel.π _) (cokernel.condition _)

def augmentation (z : R) (K : Complex R) : step z K ⟶ restrict z K :=
  mappingCone.descShortComplex (sequence z K)

/-- Lemma 2 for a single independent equation, already tensored with K(f).
No regularity of the f's is required. -/
theorem quasi (z : R) (K : Complex R) (reg : ∀ n, IsSMulRegular (K.X n) z) :
    QuasiIso (augmentation z K) := by
  haveI : Mono (z • 𝟙 K) := HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr (reg n)
  have h : (sequence z K).ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (z • 𝟙 K))
    mono_f := by change Mono (z • 𝟙 K); infer_instance
    epi_g := by change Epi (cokernel.π (z • 𝟙 K)); infer_instance }
  exact mappingCone.quasiIso_descShortComplex h

/-- A sequence of equation eliminations. Each intermediate identification
is a chain isomorphism, so changes of local trivializations are allowed. -/
inductive Eliminate : ∀ {K L : Complex R}, (K ⟶ L) → Prop
  | iso {K L : Complex R} (e : K ≅ L) : Eliminate e.hom
  | cons (z : R) (K : Complex R) (h : ∀ n, IsSMulRegular (K.X n) z)
      {L : Complex R} {g : restrict z K ⟶ L} (tail : Eliminate g) :
      Eliminate (augmentation z K ≫ g)
  | comp {K L M : Complex R} {f : K ⟶ L} {g : L ⟶ M} :
      Eliminate f → Eliminate g → Eliminate (f ≫ g)

theorem Eliminate.quasiIso {K L : Complex R} {f : K ⟶ L} (h : Eliminate f) :
    QuasiIso f := by
  induction h with
  | iso e => infer_instance
  | cons z K h _ ih =>
    haveI := quasi z K h
    infer_instance
  | comp _ _ ih₁ ih₂ => infer_instance
end
end Commuting.Koszul
