import Commuting.V2.Direct
import Commuting.V2.Retraction
import Commuting.ShortV2.Origin
import Commuting.ShortV2.Normal

/-! Splitting and the bigraded fixed ring follow before any use of Gi 1.3.5.
The only use of that corollary is the final transfer of Cohen–Macaulayness. -/
namespace Commuting.V2.SectionModel.Gi453
open Module LieAlgebra Flag Inner ShortV2
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [Fintype κ] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {t : Basis κ k H} {M : SectionModel e C t} (g : M.Gi453) (D : g.Stacks)
attribute [local instance] Paper.ambientImage Paper.viaPullback Inner.domain
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 2700000
include D

theorem shortSplit :
    ∃ p : Xnorm e H →ₗ[Coord e] Coord e, Function.LeftInverse p ((data H).pullback e) ∧
      ∀ i x, hasWeight e ((data H).normalizedScale e) i x → p x ∈ biPiece e i := by
  classical
  obtain ⟨τ,hτ⟩ := g.direct D
  exact retraction e (data H) τ (origin_of_trace e H τ hτ)

theorem shortProposition :
    ∃ p : Xnorm e H →ₗ[Ambient ι k] Coord e, Function.LeftInverse p ((data H).pullback e) ∧
      ∀ i x, hasWeight e ((data H).normalizedScale e) i x → p x ∈ biPiece e i := by
  obtain ⟨p,hp,hg⟩ := g.shortSplit D
  letI : IsScalarTower (Ambient ι k) (Coord e) (Xnorm e H) :=
    IsScalarTower.of_algebraMap_eq (R := Ambient ι k) (S := Coord e) (A := Xnorm e H) (fun _ => rfl)
  exact ⟨p.restrictScalars (Ambient ι k),hp,hg⟩

theorem shortFixedRing :
    Nonempty (GradedFixedIso (biPiece e) (pieces e (data H)) (Inner.weyl e H)) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) := by
  obtain ⟨p,hp,_⟩ := g.shortSplit D
  letI := (data H).normal e
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  exact ⟨⟨fixedIso e (data H) (V H) (Paper.restriction e (affine k L)
    (integrates k L) (fixesCenter k L)) p hp⟩,normal_of_retract p hp⟩

theorem shortMain (gi135 : CohenMacaulay (reducedNormalization (Coord e))) :
    Paper.Conclusion e (data H) (V H) := by
  obtain ⟨⟨f⟩,hd,hn⟩ := g.shortFixedRing D
  exact ⟨⟨f.equiv,f.forward,fun i a =>
    (mem_pieces e (data H) i (f.equiv a)).symm.trans (f.degree i a)⟩,hd,hn,cm_of_normal gi135⟩

end
end Commuting.V2.SectionModel.Gi453
