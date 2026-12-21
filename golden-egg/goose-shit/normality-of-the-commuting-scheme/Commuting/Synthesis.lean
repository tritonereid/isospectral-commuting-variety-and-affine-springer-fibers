import Commuting.Paper
import Commuting.OrbitScale
import Commuting.Eigen

namespace Commuting
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Module.Basis ι k L)
    {W : Type*} [Group W] [Fintype W] [DecidableEq W]
    {B : Type u} [CommRing B] [Algebra (Coord e) B]
    (T : kˣ × kˣ →* (B ≃+* B))
    (comm : ∀ u v x, T (u,v) (algebraMap (Coord e) B x) = algebraMap _ _ (dilation e u v x))

include comm in
/-- An alternative to grading the normalization: extract the constant
component in the space of possible values of polynomial-linear traces. -/
theorem split_by_dilation (t : B →ₗ[Coord e] Coord e) (H : TraceCharts e W t) :
    ∃ p : B →ₗ[Coord e] Coord e, Function.LeftInverse p (algebraMap (Coord e) B) := by
  apply retract_of_value (k := k) (trace_unit e t H)
  exact extract_origin e _ (stable_values _ _ (comm (two k) (two k))) _ ⟨t,rfl⟩

variable [IsDomain B] [IsIntegrallyClosed B] (σ : W →* (B ≃ₐ[Coord e] B))

include comm in
theorem synthesis (t : B →ₗ[Coord e] Coord e) (H : TraceCharts e W t)
    (cover : IsDomain (Coord e) → Nonempty (GenericCover σ))
    (cmX : CohenMacaulay B) :
    (∃ f : Coord e ≃ₐ[Coord e] invariants σ,
      (∀ x, (f x : B) = algebraMap (Coord e) B x) ∧
      ∀ i x, hasWeight e T i (f x) ↔ x ∈ biPiece e i) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  obtain ⟨p,hp⟩ := split_by_dilation e T comm t H
  obtain ⟨hd,hn⟩ := normal_of_retract p hp
  obtain ⟨G⟩ := cover hd
  let f := fixedEquiv σ p hp (GenericCover.denominators σ G)
  have hu : IsUnit (Fintype.card W : invariants σ) := by
    have hk : IsUnit (Fintype.card W : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa using (hk.map (algebraMap k (Coord e))).map f.toRingEquiv
  exact ⟨⟨f, fun _ => rfl,weight_iff e T comm hp.injective⟩,hd,hn,
    CohenMacaulay.of_equiv f.toRingEquiv (Ginzburg.fixed_cm σ hu cmX)⟩

namespace Paper
variable {G : Type u} (P : OrbitData k L G) [IsDomain (P.imageRing e)]
    (S : OrbitData.Reparam P W)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Conditional main result for the actual projection, without assuming
a grading on the normalization, reducedness, or CM downstairs. -/
theorem normality (t : P.normalized e →ₗ[Coord e] Coord e) (H : TraceCharts e W t)
    (cover : IsDomain (Coord e) → Nonempty (GenericCover (weyl e P S)))
    (cmX : CohenMacaulay (P.normalized e)) :
    (∃ f : Coord e ≃ₐ[Coord e] invariants (weyl e P S),
      (∀ x, (f x : P.normalized e) = P.pullback e x) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i (f x) ↔ x ∈ biPiece e i) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  letI := P.normal e
  exact synthesis e (P.normalizedScale e) (P.pullback_dilation e) (weyl e P S) t H cover cmX
end Paper
end
end Commuting
