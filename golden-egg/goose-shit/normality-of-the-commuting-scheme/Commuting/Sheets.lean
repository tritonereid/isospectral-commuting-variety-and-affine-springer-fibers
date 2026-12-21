import Commuting.Main
import Commuting.Duality
import Commuting.TracePairing

namespace Commuting
open Polynomial
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) {B : Type*} [CommRing B] [Algebra (Coord e) B]

/-- On a split sheet the transpose acts on functions on the affine line.
Only the values at the two endpoints are used. -/
def Joined (k : Type*) [Field k] (x y : k) : Prop :=
  ∃ f : k[X] ≃ₗ[k[X]] k[X], (f 1).eval 0 = x ∧ (f 1).eval 1 = y

theorem joined_unit {x y : k} (h : Joined k x y) :
    ∃ p : k[X], IsUnit p ∧ p.eval 0 = x ∧ p.eval 1 = y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f 1,(sheet_unit f).1,hf⟩

/-- Data over the Cartan slice. Functions at points outside the union
of regular charts are arbitrary. A split fiber is indexed by W, with
the identity sheet corresponding to the chosen Borel. -/
structure Sheets (W : Type*) [Group W] [DecidableEq W] (t : B →ₗ[Coord e] Coord e) where
  cartan : Submodule k L
  reg : cartan → Prop
  a₀ : cartan
  regular : reg a₀
  regular_smul : ∀ s : k, s ≠ 0 → reg (s • a₀)
  fiber : cartan → cartan → (W → k) →ₗ[k] k
  value : ∀ s : k, s ≠ 0 →
    point e (s • (a₀ : L)) 0 (lie_zero _) (t 1) = fiber (s • a₀) 0 1
  rows : ∀ a, reg a → ∀ b c, Joined k (weights (fiber a b) 1) (weights (fiber a c) 1)
  cols : ∀ b, reg b → ∀ a c, Joined k (weights (fiber a b) 1) (weights (fiber c b) 1)
  move : W → cartan ≃ₗ[k] cartan
  regular_move : ∀ w a, reg a → reg (move w a)
  equivariance : ∀ w a b, reg a ∨ reg b → ∀ f : W → k,
    fiber (move w a) (move w b) (fun v => f (w*v)) = fiber a b f

namespace Sheets
variable {e} {W : Type*} [Group W] [DecidableEq W]
    {t : B →ₗ[Coord e] Coord e} (S : Sheets e W t)

theorem move_weight (w : W) (a b : S.cartan) (h : S.reg a ∨ S.reg b) :
    weights (S.fiber a b) w = weights (S.fiber (S.move w a) (S.move w b)) 1 := by
  have eq : (fun v => (Pi.single w (1:k) : W → k) (w*v)) = Pi.single 1 1 := by
    funext v
    simp [Pi.single_apply]
  unfold weights
  rw [← S.equivariance w a b h,eq]

variable [Fintype W]
def charts : TraceCharts e W t where
  cartan := S.cartan
  reg := S.reg
  a₀ := S.a₀
  regular := S.regular
  u := fun a b => weights (S.fiber a b) 1
  rows := fun a ha b c => joined_unit (S.rows a ha b c)
  cols := fun b hb a c => joined_unit (S.cols b hb a c)
  fiber := fun s => S.fiber (s • S.a₀) 0
  value := S.value
  perfect := by
    intro s hs w
    have hr := S.regular_smul s hs
    rw [S.move_weight w _ _ (Or.inl hr)]
    obtain ⟨p,hu,hp,_⟩ := joined_unit
      (S.rows _ (S.regular_move w _ hr) (S.move w 0) 0)
    rw [← hp]
    exact (hu.map (evalRingHom 0)).ne_zero
  orbit := fun s hs w => ⟨_,_,Or.inl (S.regular_move w _ (S.regular_smul s hs)),
    S.move_weight w _ _ (Or.inl (S.regular_smul s hs))⟩

theorem lemmaThree :
    ∃ c : kˣ, ∀ a b, S.reg a ∨ S.reg b → ∀ f : W → k, S.fiber a b f = (c:k) * ∑ w, f w := by
  let u := fun a b => weights (S.fiber a b) 1
  obtain ⟨p,hp,he,_⟩ := joined_unit (S.rows _ S.regular S.a₀ 0)
  have hu : IsUnit (u S.a₀ S.a₀) := by
    unfold u
    rw [← he]
    exact hp.map (evalRingHom (0:k))
  refine ⟨hu.unit,fun a b hab f => ?_⟩
  apply scalar_trace _ S.reg u S.charts.rows S.charts.cols S.regular S.regular _ f
  intro w
  exact ⟨_,_,hab.imp (S.regular_move w _) (S.regular_move w _),S.move_weight w a b hab⟩
end Sheets
end
end Commuting
