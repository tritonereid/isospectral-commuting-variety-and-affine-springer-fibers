import Mathlib.Algebra.MvPolynomial.Funext
import Commuting.Chevalley.Charpoly
import Commuting.Coordinates
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The universal adjoint matrix in coordinates over a coefficient algebra.
The bracket equations and the adjoint action use the same basis. -/
namespace Commuting.Richardson
open Module LieAlgebra MvPolynomial
noncomputable section
variable {k L ι R S : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def mat : (ι → R) →ₗ[R] Matrix ι ι R where
  toFun x i j := ∑ r, x r * algebraMap k R (e.coord i ⁅e r,e j⁆)
  map_add' x y := by ext i j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext i j; simp [mul_assoc,Finset.mul_sum]

theorem mat_apply (x : ι → R) (i j : ι) :
    mat e x i j = ∑ r, x r * algebraMap k R (e.coord i ⁅e r,e j⁆) := rfl

theorem map_mat (φ : R →ₐ[k] S) (x : ι → R) : (mat e x).map φ = mat e (φ ∘ x) := by
  ext i j
  simp [mat_apply]

def br (x y : ι → R) : ι → R := (mat e x).mulVec y

theorem map_br (φ : R →ₐ[k] S) (x y : ι → R) : φ ∘ br e x y = br e (φ ∘ x) (φ ∘ y) := by
  funext i
  exact (φ.toRingHom.map_mulVec _ _ _).trans (by rw [br,← map_mat]; rfl)

theorem eval_eq (x y : ι → R) (i : ι) :
    aeval (Sum.elim x y) (equation e i) = br e x y i := by
  rw [br,Matrix.mulVec,dotProduct,equation]
  simp only [mat_apply,map_sum,map_mul,aeval_C,aeval_X,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  change algebraMap k R (e.repr ⁅e r,e j⁆ i) * (x r * y j) =
    x r * algebraMap k R (e.repr ⁅e r,e j⁆ i) * y j
  ring

theorem br_repr (x y : L) :
    br e (e.equivFun x) (e.equivFun y) = e.equivFun ⁅x,y⁆ := by
  funext i
  rw [← eval_eq]
  exact equation_eval e x y i

theorem pairs_ext [Infinite k] (p q : Ambient ι k)
    (h : ∀ x y : L, pairEval e x y p = pairEval e x y q) : p = q := by
  apply MvPolynomial.funext
  intro z
  let x := e.equivFun.symm (fun i => z (.inl i))
  let y := e.equivFun.symm (fun i => z (.inr i))
  have hz : Sum.elim (e.equivFun x) (e.equivFun y) = z := by
    simp only [x,y,LinearEquiv.apply_symm_apply]
    funext i
    cases i <;> rfl
  change aeval z p = aeval z q
  rw [← hz]; exact h x y

variable [DecidableEq ι]

theorem mat_repr (x : L) : mat e (e.equivFun x) = LinearMap.toMatrix e e (ad k L x) := by
  rw [← Flag.matrix_eval]
  ext i j
  simp [Flag.universal,mat_apply]

theorem specialize_mat (φ : R →ₐ[k] S) (x : ι → R) :
    φ.toRingHom.mapMatrix (mat e x) = mat e (φ ∘ x) := map_mat e φ x

theorem mat_lie_k (x y : L) :
    mat e (br e (e.equivFun x) (e.equivFun y)) =
      mat e (e.equivFun x) * mat e (e.equivFun y) -
      mat e (e.equivFun y) * mat e (e.equivFun x) := by
  rw [br_repr,mat_repr,mat_repr,mat_repr,LieHom.map_lie,Ring.lie_def,map_sub]
  rw [LinearMap.toMatrix_mul,LinearMap.toMatrix_mul]

def firstX (ι k : Type*) [Field k] (i : ι) : Ambient ι k := X (.inl i)
def secondX (ι k : Type*) [Field k] (i : ι) : Ambient ι k := X (.inr i)

omit [Fintype ι] [DecidableEq ι] in
theorem pair_first (x y : ι → R) :
    (aeval (Sum.elim x y) : Ambient ι k →ₐ[k] R) ∘ firstX ι k = x := by
  funext i; simp [firstX]

omit [Fintype ι] [DecidableEq ι] in
theorem pair_second (x y : ι → R) :
    (aeval (Sum.elim x y) : Ambient ι k →ₐ[k] R) ∘ secondX ι k = y := by
  funext i; simp [secondX]

theorem mat_lie [Infinite k] (x y : ι → R) :
    mat e (br e x y) = mat e x * mat e y - mat e y * mat e x := by
  let X := firstX ι k
  let Y := secondX ι k
  have h : mat e (br e X Y) = mat e X * mat e Y - mat e Y * mat e X := by
    apply Matrix.ext
    intro i j
    apply pairs_ext e
    intro u v
    let f : Ambient ι k →ₐ[k] k := aeval (Sum.elim (e.equivFun u) (e.equivFun v))
    change f.toRingHom.mapMatrix (mat e (br e X Y)) i j =
      f.toRingHom.mapMatrix (mat e X * mat e Y - mat e Y * mat e X) i j
    rw [specialize_mat,map_br,map_sub,map_mul,map_mul,specialize_mat,specialize_mat,
      pair_first,pair_second,mat_lie_k]
  let f : Ambient ι k →ₐ[k] R := aeval (Sum.elim x y)
  have he := congrArg f.toRingHom.mapMatrix h
  rwa [specialize_mat,map_br,map_sub,map_mul,map_mul,specialize_mat,specialize_mat,
    pair_first,pair_second] at he

end
end Commuting.Richardson
