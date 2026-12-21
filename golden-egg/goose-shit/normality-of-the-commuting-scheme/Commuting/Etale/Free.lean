import Commuting.Etale.Cartan

namespace Commuting.Regular
open LieAlgebra Module Flag Torsor
noncomputable section
attribute [local instance] OrbitData.projectedAlgebra
universe u
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (c : A.FixesCenter) (b : Bool)

include U E in
theorem on_cartan (a : H) : LieAlgebra.IsRegular k (a:L) ↔ Flag.Regular H a := by
  rw [isRegular_iff_finrank_engel_eq_rank,← dim_cartan U E H]
  refine ⟨fun h => regular_of_engel H a ?_,fun h => by rw [engel_eq H a h]⟩
  exact (LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (le_engel H a) h.le)).symm

abbrev orbit (A : Adjoint k L G) := A.orbit (Reductive.diagonal H)
abbrev action (A : Adjoint k L G) := (A.representatives H (Reductive.diagonal H)).reparam

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000
include U E c in
theorem free : FreeOver k (atChart e b) ((orbit H A).weyl e (action H A)) := by
  let P := orbit H A
  let V := action H A
  intro φ hd w hw
  let a : H := P.cartanCoord e b φ
  have ha : Flag.Regular H a := (on_cartan U E H a).mp (P.coord_regular e b φ hd)
  have he : A.action H w⁻¹ a = a := P.coord_fixed e b V φ w hw
  apply inv_eq_one.mp
  apply Flag.free U E c a ha
  change A.action H w⁻¹ a = A.action H 1 a
  rw [he,map_one]
  rfl

end
end Commuting.Regular
