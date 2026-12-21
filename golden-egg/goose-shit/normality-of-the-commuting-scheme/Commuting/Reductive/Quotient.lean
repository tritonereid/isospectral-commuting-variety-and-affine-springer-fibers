import Commuting.Reductive.Criterion
import Mathlib.Algebra.Lie.Quotient

/-! A Lie algebra with central radical has Killing quotient by its centre. -/
namespace Commuting.Reductive
open LieAlgebra LieModule
noncomputable section
variable (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]

abbrev Q := L ⧸ (center k L)

def projection : L →ₗ⁅k⁆ Q k L where
  __ := (center k L).toSubmodule.mkQ
  map_lie' := rfl

abbrev p := (projection k L).toLinearMap

theorem p_lie (x y : L) : p k L ⁅x,y⁆ = ⁅p k L x,p k L y⁆ := rfl

theorem p_surjective : Function.Surjective (p k L) :=
  LieSubmodule.Quotient.surjective_mk' (center k L)

theorem p_eq_zero (x : L) : p k L x = 0 ↔ x ∈ center k L :=
  LieSubmodule.Quotient.mk_eq_zero' (N := center k L) (m := x)

theorem commutes (x y : L) (hx : p k L x = 0) : ⁅x,y⁆ = 0 := by
  rw [← lie_skew,((p_eq_zero k L x).mp hx) y,neg_zero]

theorem abelian_lifts (I : LieIdeal k (Q k L)) [IsLieAbelian I] :
    derivedSeriesOfIdeal k L 1 (I.comap (projection k L)) ≤ center k L := by
  let J := I.comap (projection k L)
  intro z hz
  change z ∈ ⁅J,J⁆ at hz
  rw [← LieSubmodule.mem_toSubmodule,LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hx
    rw [← p_eq_zero,p_lie]
    exact congrArg Subtype.val (IsTrivial.trivial (⟨p k L x,hx⟩ : I) (⟨p k L y,hy⟩ : I))
  | zero => exact LieSubmodule.zero_mem _
  | add _ _ _ _ h g => exact (center k L).toSubmodule.add_mem h g
  | smul r _ _ h => exact (center k L).toSubmodule.smul_mem r h

variable [HasCentralRadical k L] [FiniteDimensional k L]

theorem trivial_radical : HasTrivialRadical k (Q k L) := by
  apply (hasTrivialRadical_iff_no_abelian_ideals k _).mpr
  intro I hI
  let J := I.comap (projection k L)
  have hs : IsSolvable J := by
    apply IsSolvable.mk (R := k) (k := 1+1)
    rw [LieIdeal.derivedSeries_eq_bot_iff,derivedSeriesOfIdeal_add,
      ← abelian_iff_derived_one_eq_bot]
    exact abelian_of_le_center k L _ (abelian_lifts k L I)
  have hj := (LieAlgebra.LieIdeal.solvable_iff_le_radical k L J).mp hs
  rw [radical_eq_center] at hj
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y,rfl⟩ := p_surjective k L x
  exact (p_eq_zero k L y).mpr (hj hx)

variable [CharZero k] [IsAlgClosed k]

theorem quotient_killing : IsKilling k (Q k L) :=
  (Cartan.killing_iff k _).mpr (trivial_radical k L)

end
end Commuting.Reductive
