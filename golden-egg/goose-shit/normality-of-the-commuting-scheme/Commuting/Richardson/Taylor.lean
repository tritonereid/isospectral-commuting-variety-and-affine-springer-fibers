import Commuting.Richardson.Cut
import Commuting.Chevalley.Derivative

/-! Linearization over an arbitrary field extension at a rational point. -/
namespace Commuting.Richardson
open MvPolynomial Module
noncomputable section
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] (a : σ → K)

abbrev up (K : Type*) [Field K] [Algebra k K] :=
  MvPolynomial.map (σ := σ) (algebraMap k K)

theorem evaluate_up (p : MvPolynomial σ k) : aeval a (up K p) = aeval a p := by
  change eval a (map (algebraMap k K) p) = _
  exact eval_map _ _ _

theorem residue (p : MvPolynomial σ k) : up K p - C (aeval a p) ∈ m a := by
  rw [eval_zero,map_sub,evaluate_up,aeval_C,Algebra.algebraMap_self_apply,sub_self]

def grad (p : MvPolynomial σ k) (i : σ) := aeval a (pderiv i p)

theorem grad_add (p q : MvPolynomial σ k) : grad a (p+q) = grad a p + grad a q := by
  ext i
  simp [grad]

theorem grad_mul (p q : MvPolynomial σ k) :
    grad a (p*q) = (aeval a q) • grad a p + (aeval a p) • grad a q := by
  ext i
  simp [grad,add_comm]

theorem grad_C (r : k) : grad a (C r) = 0 := by ext; simp [grad]

theorem grad_X [DecidableEq σ] (j : σ) :
    grad a (X j : MvPolynomial σ k) = Pi.single j 1 := by
  ext i
  by_cases he : j = i
  · subst j; simp [grad]
  simp [grad,pderiv_X_of_ne he,Ne.symm he]

variable [Fintype σ]
theorem taylor (p : MvPolynomial σ k) :
    up K p - C (aeval a p) - combo (diffVar a) (grad a p) ∈ m a * m a := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [grad_C,map_zero,aeval_C,up,map_C,sub_self,sub_zero]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add,map_add,map_add,grad_add,map_add]
    convert (m a * m a).add_mem hp hq using 1
    ring
  | mul_X p j hp =>
    rw [map_mul,map_mul,grad_mul,aeval_X,grad_X,map_add,map_smul,map_smul,
      combo_single,Algebra.smul_def,Algebra.smul_def]
    have h₁ := (m a * m a).mul_mem_left (C (a j)) hp
    have h₂ := Ideal.mul_mem_mul (residue a p) (coord_mem a j)
    rw [show up K (X j : MvPolynomial σ k) = X j from map_X _ _]
    change up K p * X j - C (aeval a p * a j) -
      (C (a j) * combo (diffVar a) (grad a p) + C (aeval a p) * diffVar a j) ∈ m a * m a
    rw [map_mul]
    convert (m a * m a).add_mem h₁ h₂ using 1
    dsimp [diffVar]
    ring

end
end Commuting.Richardson
