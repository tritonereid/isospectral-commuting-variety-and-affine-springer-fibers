import Commuting.GlobalDual.Detector
import Mathlib.Algebra.Polynomial.Div

/-! A one-variable Bockstein operation on a fibre functional.
Projectivity lets us first lift the functional to a line. The
incoming differential has zero constant term, so its first
coefficient is again linear over the original fibre. -/
namespace Commuting.GlobalDual.Detector
open Module Polynomial
noncomputable section
universe u
variable {A k : Type u} [CommRing A] [CommRing k] {φ : A →+* k}
    {Y : Koszul.Complex A} {n : ℕ}

theorem first_mul (p q : k[X]) (hq : constantCoeff q = 0) :
    (p*q).coeff 1 = constantCoeff p * q.coeff 1 := by
  obtain ⟨r,rfl⟩ := X_dvd_iff.mpr hq
  rw [mul_left_comm,coeff_X_mul,coeff_X_mul,mul_coeff_zero]
  rfl

/-- One step from degree -n to degree -n-1. The identity required
on the line involves only the two chosen elements. -/
theorem raise (μ : Detector φ Y n) [Module.Projective A (low Y n)]
    (ψ : A →+* k[X]) (h : ∀ a, constantCoeff (ψ a) = φ a)
    (v : low Y n) (w : low Y (n+1))
    (hw : ∀ f : low Y n →ₛₗ[ψ] k[X], f (δ Y n w) = X * f v) :
    ∃ ν' : Detector φ Y (n+1), ν'.eval w = μ.eval v := by
  obtain ⟨ν,hν⟩ := lift_semilinear μ.eval ψ constantCoeff h
    (fun x => ⟨C x,by simp⟩)
  let l : low Y (n+1) →ₛₗ[φ] k := {
    toFun := fun z => (ν (δ Y n z)).coeff 1
    map_add' := fun x y => by rw [map_add,map_add,coeff_add]
    map_smul' := fun a x => by
      rw [map_smul,ν.map_smulₛₗ,smul_eq_mul,first_mul _ _ ((hν _).trans (μ.kills _)),h]
      rfl }
  refine ⟨⟨l,fun z => ?_⟩,?_⟩
  · change (ν (δ Y n (δ Y (n+1) z))).coeff 1 = 0
    rw [δδ,map_zero,coeff_zero]
  · change (ν (δ Y n w)).coeff 1 = μ.eval v
    rw [hw ν,coeff_X_mul]
    exact hν v

end
end Commuting.GlobalDual.Detector
