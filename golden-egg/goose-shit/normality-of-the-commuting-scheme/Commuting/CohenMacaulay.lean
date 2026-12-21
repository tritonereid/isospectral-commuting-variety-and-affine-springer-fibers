import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.Height

namespace Commuting
open RingTheory.Sequence Submodule
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- A split injection stays split modulo any ideal. -/
theorem quotient_injective (i : M →ₗ[R] N) (p : N →ₗ[R] M)
    (hp : Function.LeftInverse p i) (I : Ideal R) :
    Function.Injective (mapQ _ _ i (smul_top_le_comap_smul_top I i)) := by
  suffices Function.LeftInverse (mapQ _ _ p (smul_top_le_comap_smul_top I p))
      (mapQ _ _ i (smul_top_le_comap_smul_top I i)) from this.injective
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x => simp only [mapQ_apply, hp x]

theorem regular_summand (i : M →ₗ[R] N) (p : N →ₗ[R] M)
    (hp : Function.LeftInverse p i) {xs : List R} (h : IsWeaklyRegular N xs) :
    IsWeaklyRegular M xs := by
  constructor
  intro j hj x y hxy
  let I := Ideal.ofList (xs.take j)
  let f := mapQ _ _ i (smul_top_le_comap_smul_top I i)
  apply quotient_injective i p hp I
  apply h.regular_mod_prev j hj
  exact (map_smul f xs[j] x).symm.trans ((congrArg f hxy).trans (map_smul f xs[j] y))

/-- Maximal-ideal regular sequence criterion for a Noetherian ring.
For a finite module of full support this is the maximal CM criterion. -/
def FullDepth (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : Ideal R, m.IsMaximal → ∃ xs : List R,
    (∀ x ∈ xs, x ∈ m) ∧ (xs.length : ENat) = m.height ∧ IsWeaklyRegular M xs

def CohenMacaulay (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ FullDepth R R

/-- Gi §6.4, descent from the finite pushforward to a direct summand. -/
theorem fullDepth_summand (i : M →ₗ[R] N) (p : N →ₗ[R] M)
    (hp : Function.LeftInverse p i) (h : FullDepth R N) : FullDepth R M := by
  intro m hm
  obtain ⟨xs, hmem, hlen, hreg⟩ := h m hm
  exact ⟨xs, hmem, hlen, regular_summand i p hp hreg⟩

theorem cm_of_retraction [IsNoetherianRing R] {B : Type*} [CommRing B] [Algebra R B]
    (p : B →ₗ[R] R) (hp : Function.LeftInverse p (algebraMap R B))
    (h : FullDepth R B) : CohenMacaulay R :=
  ⟨inferInstance, fullDepth_summand (Algebra.linearMap R B) p hp h⟩
end Commuting
