import Commuting.GlobalDual.Point
import Commuting.Smooth.Engel

/-! A single ordinary flag fibre over a regular Cartan element
suffices to detect a nonzero value of the global transpose. -/
namespace Commuting.GlobalDual
open CategoryTheory Module LieAlgebra Flag
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (a : H)

theorem split_cartan (ha : Flag.Regular H a) :
    LinearMap.ker (ad k L (a:L)) = H.toSubmodule ∧
      IsCompl H.toSubmodule (LinearMap.range (ad k L (a:L))) := by
  have hk : LinearMap.ker (ad k L (a:L)) = H.toSubmodule :=
    Submodule.ext (Flag.centralizer (Reductive.diagonal H) a ha)
  refine ⟨hk,(Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_⟩
  · rw [← hk,add_comm,LinearMap.finrank_range_add_finrank_ker]
  · rw [Submodule.disjoint_def]
    intro z hz hr
    obtain ⟨y,rfl⟩ := hr
    exact (Flag.centralizer (Reductive.diagonal H) a ha y).mpr
      (Regular.preimage H a ha hz)

namespace Restriction
variable {ρ : Restriction e Y} {a}

theorem cartan_nonzero (ha : Flag.Regular H a)
    (q : ρ.Point (a:L) H.toSubmodule (finrank k H))
    (P : Y ⟶ dual Y (Fintype.card ι)) [QuasiIso P] (hp : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i)) :
    ∃ (α : Fin (Fintype.card ι) → Dual k L) (z : Y.homology 0),
      point e (a:L) 0 (lie_zero _) (ρ.paired P α z) ≠ 0 := by
  obtain ⟨hk,hc⟩ := split_cartan a ha
  obtain ⟨s,hs,hv⟩ := detect_top q hp hk hc
  exact ρ.paired_nonzero P hp van _ s hs hv

/-- Only the exterior degree dim t at one fixed Borel is tested. -/
theorem flag_nonzero (C : Chamber H) (ha : Flag.Regular H a)
    (q : ρ.Point (a:L) C.b.toSubmodule (finrank k H))
    (P : Y ⟶ dual Y (Fintype.card ι)) [QuasiIso P] (hp : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i)) :
    ∃ (α : Fin (Fintype.card ι) → Dual k L) (z : Y.homology 0),
      point e (a:L) 0 (lie_zero _) (ρ.paired P α z) ≠ 0 :=
  cartan_nonzero ha (q.restrict (show H.toSubmodule ≤ C.b.toSubmodule from C.cartan_le))
    P hp van

end Restriction
end
end Commuting.GlobalDual
