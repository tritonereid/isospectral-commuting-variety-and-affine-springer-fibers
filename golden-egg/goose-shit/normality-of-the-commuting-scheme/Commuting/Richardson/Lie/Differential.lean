import Commuting.Richardson.Lie.Matrix
import Commuting.Richardson.Line
import Commuting.Connection.Trace

/-! Differentiating the universal adjoint and commuting equations. -/
namespace Commuting.Richardson
open Module MvPolynomial
noncomputable section
universe u
variable {k L K ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L) [Field K] [Algebra k K]
    (x y : ι → K) (d : Derivation k K K)

theorem d_mat (i j : ι) : d (mat e x i j) = mat e (values x k d) i j := by
  rw [mat_apply,mat_apply,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,zero_add,smul_eq_mul,mul_comm]
  rfl

theorem d_br :
    values (br e x y) k d = br e (values x k d) y + br e x (values y k d) := by
  funext i
  change d (∑ j, mat e x i j * y j) = _
  rw [map_sum]
  simp only [br,Matrix.mulVec,dotProduct,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,d_mat,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (y j)]
  rfl

theorem d_adj [DecidableEq ι] :
    (Connection.coordinate d ι).derivative (mat e x).toLin' =
      (mat e (values x k d)).toLin' := by
  apply LinearMap.ext
  intro y
  change values (br e x y) k d - br e x (values y k d) = br e (values x k d) y
  rw [d_br,add_sub_cancel_right]

theorem trace_adj [DecidableEq ι] [CharZero k] [CharZero K] [IsAlgClosed K]
    (hy : br e x y = 0) (hv : ∀ n : ℕ,
      ((mat e x)^n * mat e (values x k d)).trace = 0) :
    (mat e y * mat e (values x k d)).trace = 0 := by
  have h : Commute (mat e x).toLin' (mat e y).toLin' := by
    have he := mat_lie e x y
    rw [hy,map_zero,eq_comm,sub_eq_zero] at he
    change (mat e x).toLin'.comp (mat e y).toLin' =
      (mat e y).toLin'.comp (mat e x).toLin'
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,he]
  rw [← Matrix.trace_toLin'_eq,Matrix.toLin'_mul,← d_adj]
  apply Connection.trace_test _ _ _ h
  intro n
  rw [d_adj,← Matrix.toLin'_pow,Module.End.mul_eq_comp,← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq,hv]

variable {x y} (h : Generic (Sum.elim x y) (equation e))

include h in
theorem commuting : br e x y = 0 := by
  ext i
  rw [← eval_eq,zero h,Pi.zero_apply]

def centralizer : Submodule K (ι → K) := LinearMap.ker (mat e x).mulVecLin

theorem centralizer_mem (v : ι → K) : v ∈ centralizer e (x := x) ↔ br e x v = 0 :=
  Iff.rfl

include h in
theorem vertical (hx : values x k d = 0) : values y k d ∈ centralizer e (x := x) := by
  have he := d_br e x y d
  rw [commuting e h,hx,show br e (0 : ι → K) y = 0 from by
    rw [br,map_zero,Matrix.zero_mulVec],zero_add] at he
  rw [centralizer_mem,← he]
  exact funext fun _ => map_zero d

include h in
theorem full [Infinite K] (hr : Realizes (Sum.elim x y) k) (w : ι → K)
    (hw : w ∈ centralizer e (x := x)) :
    ∃ d : Derivation k K K, values x k d = 0 ∧ values y k d = w := by
  let v : ι ⊕ ι → K := Sum.elim 0 w
  have he (t : K) : Sum.elim x y + t • v = Sum.elim x (y + t • w) := by
    ext i
    cases i <;> simp [v]
  have hl (t : K) (i : ι) : aeval (Sum.elim x y + t • v) (equation e i) = 0 := by
    rw [he,eval_eq]
    change ((mat e x).mulVecLin (y + t • w)) i = _
    rw [map_add,map_smul,show (mat e x).mulVecLin y = 0 from commuting e h,
      show (mat e x).mulVecLin w = 0 from hw,smul_zero,add_zero,Pi.zero_apply]
  obtain ⟨d,hd⟩ := line_lift h hr hl
  exact ⟨d,funext fun i => congrFun hd (.inl i),funext fun i => congrFun hd (.inr i)⟩
end
end Commuting.Richardson
