import Commuting.Perfect
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Normalize the chosen top form on the ordered basis, so the induced
map in degree zero uses the usual quotient by the bracket ideal. -/
namespace Commuting.ShiftV2
open Module Exterior
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def scale (V : Volume R M n) (u : Rˣ) : Volume R M n where
  out := u.val • V.out
  vanishes h hx := by rw [LinearMap.smul_apply,V.vanishes h hx,smul_zero]
  detects x h := V.detects x (fun y => by
    have hy := h y
    rw [LinearMap.smul_apply,smul_eq_mul] at hy
    exact (u.isUnit.mul_right_eq_zero).mp hy)
  represents f := by
    obtain ⟨x,hx⟩ := V.represents ((u⁻¹).val • f)
    exact ⟨x,fun y => by rw [LinearMap.smul_apply,hx,LinearMap.smul_apply,
      smul_smul,Units.mul_inv,one_smul]⟩

variable (b : Basis (Fin n) R M)

def normalization (V : Volume R M n) : Rˣ :=
  let f := exteriorPower.alternatingMapLinearEquiv b.det
  let v := exteriorPower.ιMulti R n b
  let w := V.topLine.symm 1
  have h : V.topLine v * f w = 1 := by
    have e : V.topLine v • w = v := by
      apply V.topLine.injective
      rw [map_smul,show V.topLine w = 1 from V.topLine.apply_symm_apply _,smul_eq_mul,mul_one]
    rw [← smul_eq_mul,← map_smul,e]
    exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b).trans b.det_self
  ⟨f w,V.topLine v,(mul_comm _ _).trans h,h⟩

def normalized : Volume R M n :=
  scale (Volume.ofBasis b) (normalization b (Volume.ofBasis b))

theorem normalized_basis :
    (normalized b).out (exteriorPower.ιMulti R n b).val = 1 := by
  exact (normalization b (Volume.ofBasis b)).val_inv

end
end Commuting.ShiftV2
