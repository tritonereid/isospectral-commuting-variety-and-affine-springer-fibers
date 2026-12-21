import Commuting.Chevalley.Density
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! One monic polynomial in the ambient coordinates controls every
root value of a Cartan element in the fibre. -/
namespace Commuting.Flag
open Module MvPolynomial LieAlgebra LieModule
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L) [DecidableEq ι]

def universal : Matrix ι ι (MvPolynomial ι k) :=
  fun i j => ∑ r, X r * C (e.coord i ⁅e r,e j⁆)

theorem matrix_eval (x : L) :
    (universal e).map (aeval (⇑(e.repr x))) = LinearMap.toMatrix e e (ad k L x) := by
  ext i j
  rw [Matrix.map_apply,LinearMap.toMatrix_apply]
  let l : L →ₗ[k] k := {
    toFun := fun z => e.coord i ⁅z,e j⁆
    map_add' := fun z w => by rw [add_lie,map_add]
    map_smul' := fun c z => by rw [smul_lie,map_smul]; rfl }
  change aeval _ (∑ r, X r * C (l (e r))) = l x
  conv_rhs => rw [← e.sum_repr x,map_sum]
  simp only [map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,map_smul,smul_eq_mul]

def equation := (universal e).charpoly

theorem monic : (equation e).Monic := Matrix.charpoly_monic _

variable [FiniteDimensional k L]

theorem equation_eval (x : L) :
    (equation e).map (aeval (⇑(e.repr x))).toRingHom = (ad k L x).charpoly := by
  rw [equation,← Matrix.charpoly_map,← LinearMap.charpoly_toMatrix _ e]
  exact congrArg Matrix.charpoly (matrix_eval e x)

theorem root_equation {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (D : Diagonal H)
    (g : L ≃ₗ⁅k⁆ L) (a : H) (α : Weight k H L) :
    ((equation e).map (aeval (⇑(e.repr (g a)))).toRingHom).IsRoot (α a) := by
  rw [equation_eval,← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨x,hx,hn⟩ := α.exists_ne_zero
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := g x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h => hn ((equiv_zero_iff g).mp h)⟩
  rw [ad_apply,← g.map_lie,D hx a,equiv_smul]

end
end Commuting.Flag
