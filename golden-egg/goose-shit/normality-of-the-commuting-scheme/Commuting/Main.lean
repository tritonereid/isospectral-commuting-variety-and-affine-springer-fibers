import Commuting.BigEquiv
import Commuting.Dilations
import Commuting.Ginzburg
import Mathlib.RingTheory.Polynomial.Basic

namespace Commuting
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) {B W : Type*} [CommRing B] [Algebra (Coord e) B]
    [Group W] [Fintype W] [DecidableEq W]

/-- The geometric data used on the punctured line. The coefficient need
not be constant in this input. The two chart conditions apply to a single
invariant unit restricted to the Cartan. -/
structure TraceCharts (W : Type*) [Group W] [Fintype W] [DecidableEq W]
    (t : B →ₗ[Coord e] Coord e) where
  cartan : Submodule k L
  reg : cartan → Prop
  a₀ : cartan
  regular : reg a₀
  u : cartan → cartan → k
  rows : ∀ a, reg a → UnitOnLines (u a)
  cols : ∀ b, reg b → UnitOnLines (fun a => u a b)
  fiber : k → (W → k) →ₗ[k] k
  value : ∀ s : k, s ≠ 0 →
    point e (s • (a₀ : L)) 0 (lie_zero _) (t 1) = fiber s 1
  perfect : ∀ s : k, s ≠ 0 → ∀ w, weights (fiber s) w ≠ 0
  orbit : ∀ s : k, s ≠ 0 → ∀ w, ∃ a b, (reg a ∨ reg b) ∧ weights (fiber s) w = u a b

variable [CharZero k]
theorem trace_unit (t : B →ₗ[Coord e] Coord e) (H : TraceCharts e W t) :
    IsUnit (component (totalPiece e) 0 (t 1)) := by
  obtain ⟨a,b,hab,hw⟩ := H.orbit 1 one_ne_zero 1
  have hn := H.perfect 1 one_ne_zero 1
  rw [hw, constant_on_charts H.reg H.u H.rows H.cols H.regular H.regular a b hab] at hn
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply unit_component e _ H.a₀ (H.u H.a₀ H.a₀ * (Fintype.card W : k))
    (mul_ne_zero hn (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  intro s hs
  rw [H.value s hs, scalar_trace _ H.reg H.u H.rows H.cols H.regular H.regular (H.orbit s hs)]
  simp

variable (E : ℕ → AddSubgroup B) [GradedRing E]
    (graded : ∀ i x, x ∈ totalPiece e i → algebraMap (Coord e) B x ∈ E i)
include graded in
theorem proposition (t : B →ₗ[Coord e] Coord e) (H : TraceCharts e W t) :
    ∃ p : B →ₗ[Coord e] Coord e, Function.LeftInverse p (algebraMap (Coord e) B) :=
  splitting _ E t graded (trace_unit e t H)

variable [IsDomain B] [IsIntegrallyClosed B]
    (σ : W →* (B ≃ₐ[Coord e] B)) (D : ℕ × ℕ → AddSubgroup B) [GradedRing D]

include graded in
/-- The short paper's algebraic implication, with all remaining geometric
inputs explicit. B is intended to be the normalized isospectral algebra. -/
theorem main (t : B →ₗ[Coord e] Coord e) (H : TraceCharts e W t)
    (bigraded : ∀ i x, x ∈ biPiece e i → algebraMap (Coord e) B x ∈ D i)
    (generic : Birational (algebraMap (Coord e) (invariants σ)))
    (finiteImage : FullDepth (Coord e) B) :
    Nonempty (GradedFixedIso (biPiece e) D σ) ∧ IsDomain (Coord e) ∧
      IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  obtain ⟨p,hp⟩ := proposition e E graded t H
  obtain ⟨hd,hn⟩ := normal_of_retract p hp
  exact ⟨⟨⟨fixedEquiv σ p hp generic, fun _ => rfl,
    reflect_degree _ D _ hp.injective bigraded⟩⟩, hd, hn,
    cm_of_retraction p hp finiteImage⟩
end
end Commuting
