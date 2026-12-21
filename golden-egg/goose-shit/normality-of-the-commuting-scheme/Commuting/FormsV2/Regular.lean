import Commuting.FormsV2.Polynomial
import Commuting.DepthProof.SemiPower

/-! Regularity of restrictions with polynomial coefficients and a
moving linear map on fibres, checked on one-forms. -/
namespace Commuting.FormsV2.Regular
open Module LieAlgebra Excess
noncomputable section
universe u
variable {k L R V U : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Flag.Chamber H} {q : ℕ} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem dual {f : P C q → Dual k V} (h : ∀ v, (fun p => f p v) ∈ poly C q) :
    Regular C q f := by
  intro l
  obtain ⟨v,rfl⟩ := (Module.evalEquiv k V).surjective l
  exact h v

theorem wedge {x : P C q → V} {y : P C q → ExteriorAlgebra k V}
    (h : Regular C q x) (g : Regular C q y) :
    Regular C q (fun p => ExteriorAlgebra.ι k (x p) * y p) :=
  h.app (a := fun p => ((LinearMap.mul k _).flip (y p)).comp (ExteriorAlgebra.ι k))
    (fun v => g.linear (LinearMap.mul k _ (ExteriorAlgebra.ι k v)))

variable [CommRing R] [AddCommGroup U] [Module R U]
    {φ : P C q → R →+* k} (f : ∀ p, U →ₛₗ[φ p] V)
    (hφ : ∀ a, (fun p => φ p a) ∈ poly C q) (hf : ∀ v, Regular C q (fun p => f p v))

include hφ hf in
theorem power (r : ℕ) (w : ⋀[R]^r U) : Regular C q (fun p => semiPower (f p) r w) := by
  apply incl (⋀[k]^r V).subtype (⋀[k]^r V).injective_subtype
  change Regular C q (fun p => semiExterior (f p) w.val)
  obtain ⟨w,hw⟩ := w
  induction hw using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    simp only [semi_algebra]
    simpa only [Algebra.smul_def,mul_one] using
      (const (1 : ExteriorAlgebra k V)).smul (hφ a)
  | add _ _ _ _ _ hx hy => simp only [map_add]; exact hx.add hy
  | mem_mul m hm n y hy ih =>
    obtain ⟨v,rfl⟩ := hm
    simp only [map_mul,semi_ι]
    exact (hf v).wedge ih

end
end Commuting.FormsV2.Regular
