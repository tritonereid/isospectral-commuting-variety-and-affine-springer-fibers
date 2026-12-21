import Commuting.Sheets
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Commuting
open Polynomial
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) {B : Type*} [CommRing B] [Algebra (Coord e) B]
    {W : Type*} [Group W] [DecidableEq W]

omit [Group W] in
theorem weight_ne_zero (f : (W → k) →ₗ[k] k)
    (hf : Function.Injective (TracePairing.pair f)) (w : W) : weights f w ≠ 0 := by
  intro h
  let x : W → k := Pi.single w 1
  have eq : x = 0 := by
    apply hf
    apply LinearMap.ext
    intro y
    have he : x*y = y w • x := by
      funext i
      by_cases hi : i = w <;> simp [x,hi]
    change f (x*y) = f (0*y)
    change f x = 0 at h
    rw [he,map_smul,h,smul_zero,zero_mul,map_zero]
  simpa [x] using congrFun eq w

/-- Regularity along the full line plus fiberwise nondegeneracy implies
the line coefficient is a polynomial unit. -/
theorem line_unit [IsAlgClosed k] (f : k → k) (hp : ∃ p : k[X], ∀ r, p.eval r = f r)
    (hn : ∀ r, f r ≠ 0) : Joined k (f 0) (f 1) := by
  obtain ⟨p,hp⟩ := hp
  have hu : IsUnit p := by
    apply Polynomial.isUnit_iff_degree_eq_zero.mpr
    by_contra he
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p he
    exact hn r ((hp r).symm.trans hr)
  obtain ⟨u,rfl⟩ := hu
  let g : k[X] ≃ₗ[k[X]] k[X] := {
    __ := LinearMap.mul _ _ (u : k[X])
    invFun := fun x => (↑(u⁻¹) : k[X]) * x
    left_inv := fun x => Units.inv_mul_cancel_left u x
    right_inv := fun x => Units.mul_inv_cancel_left u x }
  have he : g 1 = u := mul_one _
  exact ⟨g,by rw [he,hp],by rw [he,hp]⟩

def PolynomialLines {T : Type*} [AddCommGroup T] [Module k T] (f : T → k) : Prop :=
  ∀ a b : T, ∃ p : k[X], ∀ r : k, p.eval r = f (a + r • (b-a))

theorem PolynomialLines.joined [IsAlgClosed k] {T : Type*} [AddCommGroup T] [Module k T]
    {f : T → k} (h : PolynomialLines f) (hn : ∀ x, f x ≠ 0) (a b : T) :
    Joined k (f a) (f b) := by
  simpa [add_comm] using line_unit (fun r : k => f (a + r • (b-a))) (h a b) (fun _ => hn _)

/-- Input over the Cartan, expressed without specifying any trace weights
or a global unit. Each test function has polynomial restriction to lines. -/
structure Slice (W : Type*) [Group W] (t : B →ₗ[Coord e] Coord e) where
  cartan : Submodule k L
  reg : cartan → Prop
  a₀ : cartan
  regular : reg a₀
  regular_smul : ∀ s : k, s ≠ 0 → reg (s • a₀)
  fiber : cartan → cartan → (W → k) →ₗ[k] k
  value : ∀ s : k, s ≠ 0 →
    point e (s • (a₀ : L)) 0 (lie_zero _) (t 1) = fiber (s • a₀) 0 1
  perfect : ∀ a b, reg a ∨ reg b → Function.Injective (TracePairing.pair (fiber a b))
  rows : ∀ a, reg a → ∀ f, PolynomialLines (fun b => fiber a b f)
  cols : ∀ b, reg b → ∀ f, PolynomialLines (fun a => fiber a b f)
  move : W → cartan ≃ₗ[k] cartan
  regular_move : ∀ w a, reg a → reg (move w a)
  equivariance : ∀ w a b, reg a ∨ reg b → ∀ f : W → k,
    fiber (move w a) (move w b) (fun v => f (w*v)) = fiber a b f

variable {e} [IsAlgClosed k] {t : B →ₗ[Coord e] Coord e}

def Slice.sheets (S : Slice e W t) : Sheets e W t where
  cartan := S.cartan
  reg := S.reg
  a₀ := S.a₀
  regular := S.regular
  regular_smul := S.regular_smul
  fiber := S.fiber
  value := S.value
  rows a ha := (S.rows a ha (Pi.single 1 1)).joined fun b =>
    weight_ne_zero _ (S.perfect a b (Or.inl ha)) 1
  cols b hb := (S.cols b hb (Pi.single 1 1)).joined fun a =>
    weight_ne_zero _ (S.perfect a b (Or.inr hb)) 1
  move := S.move
  regular_move := S.regular_move
  equivariance := S.equivariance

theorem Slice.lemmaThree [Fintype W] (S : Slice e W t) :
    ∃ c : kˣ, ∀ a b, S.reg a ∨ S.reg b → ∀ f : W → k,
      S.fiber a b f = (c:k) * Algebra.trace k (W → k) f := by
  rw [TracePairing.splitTrace_eq]
  exact S.sheets.lemmaThree
end
end Commuting
