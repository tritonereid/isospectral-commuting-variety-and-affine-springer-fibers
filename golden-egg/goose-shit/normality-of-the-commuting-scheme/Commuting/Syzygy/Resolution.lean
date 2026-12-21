import Commuting.Syzygy.Complex

/-! Over a polynomial ring in finitely many variables, every complex
with bounded finite cohomology admits a bounded finite projective
replacement, even if its own terms are not finitely generated. -/
namespace Commuting.Syzygy
open CategoryTheory HomologicalComplex
noncomputable section
universe u v
variable {k : Type u} {σ : Type v} [Field k] [IsAlgClosed k] [Fintype σ]

theorem polynomial : Terminates (MvPolynomial σ k) (Fintype.card σ) :=
  fun M _ _ _ h => terminate M h

variable {K : Koszul.Complex (MvPolynomial σ k)} (H : Coherent K)

def Coherent.resolution := resolve H polynomial
abbrev Coherent.model := H.resolution.complex
def Coherent.toComplex : H.model ⟶ K := H.resolution.compare

instance Coherent.quasi : QuasiIso H.toComplex := H.resolution.quasiIso

theorem Coherent.perfect : GlobalDual.Perfect H.model := H.resolution.perfect

theorem Coherent.upper : ∃ m : ℕ, ∀ n ≥ m, Subsingleton (H.model.X (n:ℤ)) :=
  H.resolution.upper

theorem Coherent.positive (h : Vanishing.Positive K) :
    Ginzburg.Parameter.Positive H.model := H.resolution.positive h

include H in
theorem Coherent.exists_finite_projective :
    ∃ X : Koszul.Complex (MvPolynomial σ k), GlobalDual.Perfect X ∧
      (∃ m : ℕ, ∀ n ≥ m, Subsingleton (X.X (n:ℤ))) ∧ ∃ f : X ⟶ K, QuasiIso f :=
  ⟨H.model,H.perfect,H.upper,H.toComplex,H.quasi⟩

end
end Commuting.Syzygy
