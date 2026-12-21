import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.LinearAlgebra.Pi

namespace Commuting
open Polynomial
variable {k T W : Type*} [Field k]

/-- Restrict a unit to an affine line joining the two points. -/
def UnitOnLines (f : T → k) : Prop :=
  ∀ a b, ∃ p : k[X], IsUnit p ∧ p.eval 0 = f a ∧ p.eval 1 = f b

theorem UnitOnLines.const {f : T → k} (h : UnitOnLines f) (a b : T) : f a = f b := by
  obtain ⟨p,hu,h₀,h₁⟩ := h a b
  obtain ⟨c,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
  simpa using h₀.symm.trans ((show (C c).eval 0 = (C c).eval 1 by simp).trans h₁)

/-- Lemma 3: both charts of the union matter, including points where
only the second entry is regular. -/
theorem constant_on_charts (reg : T → Prop) (u : T → T → k)
    (rows : ∀ a, reg a → UnitOnLines (u a))
    (cols : ∀ b, reg b → UnitOnLines (fun a => u a b))
    {a₀ b₀ : T} (ha₀ : reg a₀) (hb₀ : reg b₀)
    (a b : T) (h : reg a ∨ reg b) : u a b = u a₀ b₀ := by
  rcases h with ha | hb
  · exact ((rows a ha).const b b₀).trans ((cols b₀ hb₀).const a a₀)
  · exact ((cols b hb).const a a₀).trans ((rows a₀ ha₀).const b b₀)

section Sheets
variable [Fintype W] [DecidableEq W]
def weights (τ : (W → k) →ₗ[k] k) (w : W) : k := τ (Pi.single w 1)

theorem trace_expansion (τ : (W → k) →ₗ[k] k) (h : W → k) :
    τ h = ∑ w, weights τ w * h w := by
  have e : h = ∑ w, h w • (Pi.single w (1 : k) : W → k) := by
    ext v
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

theorem trace_unique (τ : (W → k) →ₗ[k] k) (u : W → k)
    (h : ∀ x, τ x = ∑ w, u w * x w) : weights τ = u := by
  ext w
  simp [weights, h, Pi.single_apply]

theorem scalar_trace (τ : (W → k) →ₗ[k] k) (reg : T → Prop) (u : T → T → k)
    (rows : ∀ a, reg a → UnitOnLines (u a))
    (cols : ∀ b, reg b → UnitOnLines (fun a => u a b))
    {a₀ b₀ : T} (ha₀ : reg a₀) (hb₀ : reg b₀)
    (orbit : ∀ w, ∃ a b, (reg a ∨ reg b) ∧ weights τ w = u a b) (x : W → k) :
    τ x = u a₀ b₀ * ∑ w, x w := by
  rw [trace_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨a,b,h,e⟩ := orbit w
  rw [e, constant_on_charts reg u rows cols ha₀ hb₀ a b h]
end Sheets

/-- Only the restriction to the line is tested. No reducedness of
the ambient coordinate ring is used. -/
theorem line_at_origin [Infinite k] (p : k[X]) (c : k)
    (h : ∀ t : k, t ≠ 0 → p.eval t = c) : p.eval 0 = c := by
  have hp : p = C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.diff (Set.finite_singleton (0 : k))).mono
    intro t ht
    exact (h t ht.2).trans (eval_C).symm
  simp [hp]

end Commuting
