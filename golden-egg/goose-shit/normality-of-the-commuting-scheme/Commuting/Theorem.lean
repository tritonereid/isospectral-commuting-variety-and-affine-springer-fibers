import Commuting.GiOrbit
import Commuting.Derived

namespace Commuting.Paper
open CategoryTheory
noncomputable section
universe u v w
variable {k L ι G : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Module.Basis ι k L) (P : OrbitData k L G)
    [IsDomain (P.imageRing e)] {W : Type*} [Group W] [Fintype W]
    (S : OrbitData.Reparam P W) (restriction : P.Chevalley e S)

/-- The exact bigraded statement, expressed using the two dilation
actions on the normal ring. -/
def Conclusion : Prop :=
  (∃ f : Coord e ≃ₐ[Coord e] invariants (weyl e P S),
      (∀ x, (f x : P.normalized e) = P.pullback e x) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i (f x) ↔ x ∈ biPiece e i) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e)

section Descent
variable {B : Type u} [CommRing B] [Algebra (Coord e) B] [IsDomain B] [IsIntegrallyClosed B]
    (T : kˣ × kˣ →* (B ≃+* B)) (σ : W →* (B ≃ₐ[Coord e] B))

theorem conclude (comm : ∀ u v x, T (u,v) (algebraMap (Coord e) B x) =
      algebraMap _ _ (dilation e u v x))
    (p : B →ₗ[Coord e] Coord e) (hp : Function.LeftInverse p (algebraMap (Coord e) B))
    (den : ∀ b : B, (∀ w, σ w b = b) →
      ∃ a c : Coord e, a ≠ 0 ∧ algebraMap (Coord e) B a * b = algebraMap (Coord e) B c)
    (cmX : CohenMacaulay B) :
    (∃ f : Coord e ≃ₐ[Coord e] invariants σ,
      (∀ x, (f x : B) = algebraMap (Coord e) B x) ∧
      ∀ i x, hasWeight e T i (f x) ↔ x ∈ biPiece e i) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  obtain ⟨hd,hn⟩ := normal_of_retract p hp
  have bir : Birational (algebraMap (Coord e) (invariants σ)) := by
    intro b
    obtain ⟨a,c,ha,he⟩ := den b.val b.property
    exact ⟨a,c,ha,Subtype.ext he⟩
  let f := fixedEquiv σ p hp bir
  have hu : IsUnit (Fintype.card W : invariants σ) := by
    have hk : IsUnit (Fintype.card W : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa using (hk.map (algebraMap k (Coord e))).map f.toRingEquiv
  exact ⟨⟨f,fun _ => rfl,weight_iff e T comm hp.injective⟩,hd,hn,
    CohenMacaulay.of_equiv f.toRingEquiv (Ginzburg.fixed_cm σ hu cmX)⟩
end Descent

include restriction in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Theorem from the retraction, single-element restriction, and the
upstairs CM theorem. The generic invariant field calculation is proved. -/
theorem from_retraction (p : P.normalized e →ₗ[Coord e] Coord e)
    (hp : Function.LeftInverse p (P.pullback e))
    (cmX : CohenMacaulay (P.normalized e)) : Conclusion e P S := by
  letI := P.normal e
  exact conclude e (P.normalizedScale e) (weyl e P S) (P.pullback_dilation e)
    p hp ((P.pencil e S restriction).denominators (P.image_injective e hp.injective)) cmX

variable {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ C) [IsAlgClosed k] [DecidableEq W]

include restriction in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Conditional main theorem without a generic Galois cover assumption. -/
theorem from_chevalley (I : FlagInput e (P.normalized e) D)
    (slice : Slice e W I.tau)
    (cmX : CohenMacaulay (P.normalized e)) : Conclusion e P S := by
  obtain ⟨p,hp⟩ := I.split (P.normalizedScale e) (P.pullback_dilation e) slice
  exact from_retraction e P S restriction p hp cmX

end
end Commuting.Paper
