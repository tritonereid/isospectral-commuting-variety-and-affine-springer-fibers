import Commuting.FormsV2.Section
import Commuting.FormsV2.Read

/-! Marked sections on the double Borel bundle. Evaluation is at an
actual frame above a Cartan pair. The bracket vanishes at that point. -/
namespace Commuting.V2
open Module LieAlgebra Flag GlobalDual FormsV2 Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (e : Basis ι k L) (C : Chamber H) (t : Basis κ k H)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000

omit [Fintype ι] in
theorem cartan_zero (g : adjoint k L) (a b : H) :
    (borel e C t).c (P.cartan C g a b) = 0 :=
  (congrArg (Dual.eval k C.b) ((congrArg C.ofN (P.bracket_cartan C g a b)).trans
    (map_zero C.ofN))).trans (map_zero _)

def marked : MarkedSections e C (ambient ι κ k) (mark e t) (borel e C t).total where
  rho := (augmentation e C t).chain
  evaluate g a b _ := by
    let p := P.cartan C g a b
    let φ := ((data H).atParam e (g,a,b)).comp (mark e t)
    have h (z) : (nerve e C t).base 0 z p = φ z := four_cartan e C t g a b z
    refine ⟨⟨(borel e C t).readAt p h _,(borel e C t).readAt_kills p h
      (cartan_zero e C t g a b) _,fun α => ?_⟩⟩
    apply Subtype.ext
    exact ((borel e C t).readAt_chain p h (augmentation e C t) _
      (wedgeIn e _ (ordered e α))).trans (congrArg Subtype.val (eval_ordered e p 0 _ α))

end
end Commuting.V2
