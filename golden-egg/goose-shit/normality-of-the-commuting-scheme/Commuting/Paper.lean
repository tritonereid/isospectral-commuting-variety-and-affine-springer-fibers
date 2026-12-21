import Commuting.Generic
import Commuting.Action
import Commuting.Duality

namespace Commuting.Paper
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G) {W : Type*} [Group W]

/-- Scalar action via the actual projection. -/
scoped instance viaPullback : Algebra (Coord e) (P.normalized e) :=
  (P.pullback e).toAlgebra

variable [IsDomain (P.imageRing e)] (S : OrbitData.Reparam P W)

def weyl : W →* (P.normalized e ≃ₐ[Coord e] P.normalized e) where
  toFun w := AlgEquiv.ofRingEquiv (f := Normalize.action (S.action e) w)
    (S.fixed_normalized e w)
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (map_one (Normalize.action (S.action e))) x
  map_mul' w v := AlgEquiv.ext fun x =>
    DFunLike.congr_fun (map_mul (Normalize.action (S.action e)) w v) x

variable [CharZero k] [Fintype W] [DecidableEq W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Conditional form of the theorem, using the polynomial image of
(g,a,b) ↦ (Ad_g a, Ad_g b, a,b), its normalization and the lifted action. -/
theorem theorem_of_geometry
    (E : ℕ → AddSubgroup (P.normalized e)) [GradedRing E]
    (D : ℕ × ℕ → AddSubgroup (P.normalized e)) [GradedRing D]
    (t : P.normalized e →ₗ[Coord e] Coord e) (charts : TraceCharts e W t)
    (graded : ∀ i x, x ∈ totalPiece e i → P.pullback e x ∈ E i)
    (bigraded : ∀ i x, x ∈ biPiece e i → P.pullback e x ∈ D i)
    (cover : IsDomain (Coord e) → Nonempty (GenericCover (weyl e P S)))
    (cmX : CohenMacaulay (P.normalized e)) :
    Nonempty (GradedFixedIso (biPiece e) D (weyl e P S)) ∧ IsDomain (Coord e) ∧
      IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  letI := P.normal e
  exact from_generic e (weyl e P S) E D t charts graded bigraded cover cmX
end
end Commuting.Paper
