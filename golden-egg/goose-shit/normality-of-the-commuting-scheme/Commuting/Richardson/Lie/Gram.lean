import Commuting.Richardson.Lie.Matrix
import Commuting.Richardson.Stable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Linear functionals defined by a bilinear form, in coordinates
over any scalar extension. -/
namespace Commuting.Richardson
open Module MvPolynomial
noncomputable section
variable {k L ι R S : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (F : LinearMap.BilinForm k L)

def gram : Matrix ι ι k := fun i j => F (e j) (e i)

def dualVec (x : ι → R) := ((gram e F).map (algebraMap k R)).mulVec x

theorem dualVec_apply (x : ι → R) (i : ι) :
    dualVec e F x i = ∑ j, algebraMap k R (F (e j) (e i)) * x j := rfl

theorem map_dualVec (φ : R →ₐ[k] S) (x : ι → R) :
    φ ∘ dualVec e F x = dualVec e F (φ ∘ x) := by
  funext i
  simp [dualVec_apply]

theorem dualVec_repr (x : L) (i : ι) : dualVec e F (e.equivFun x) i = F x (e i) := by
  rw [dualVec_apply]
  conv_rhs => rw [← e.sum_repr x,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm,Algebra.algebraMap_self_apply]
    rfl

theorem dot_repr (x y : L) : dualVec e F (e.equivFun x) ⬝ᵥ e.equivFun y = F x y := by
  conv_rhs => rw [← e.sum_repr y,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [dualVec_repr,map_smul,smul_eq_mul,mul_comm]; rfl

variable [DecidableEq ι] (h : F.Nondegenerate)

include h in
theorem gram_unit : IsUnit (gram e F) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  obtain ⟨x,rfl⟩ := e.equivFun.surjective x
  obtain ⟨y,rfl⟩ := e.equivFun.surjective y
  have eq : dualVec e F (e.equivFun x) = dualVec e F (e.equivFun y) := by
    simpa [dualVec] using he
  have hi := LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp h)
  apply congrArg e.equivFun
  apply hi
  apply e.ext
  intro i
  rw [← dualVec_repr,← dualVec_repr,eq]

def gramEquiv (K : Type*) [Field K] [Algebra k K] : (ι → K) ≃ₗ[K] (ι → K) := by
  let M := (algebraMap k K).mapMatrix (gram e F)
  have hi : Function.Injective M.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr
    ((gram_unit e F h).map (algebraMap k K).mapMatrix)
  exact LinearEquiv.ofBijective M.mulVecLin ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem gram_apply {K : Type*} [Field K] [Algebra k K] (v : ι → K) :
    gramEquiv e F h K v = dualVec e F v := rfl

end
end Commuting.Richardson
