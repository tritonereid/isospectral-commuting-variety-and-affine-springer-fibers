import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Cartan data used in the flag charts. Roots are the nonzero
weights of the adjoint representation. No ordering of the coefficient
field is needed. A rational functional avoiding finitely many kernels
separates the positive and negative roots. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]

abbrev Roots := {α : Weight k H L // (α : H → k) ≠ 0}

/-- The condition for simultaneous diagonalization of the adjoint
action of H. It includes the zero weight. -/
def Diagonal : Prop :=
  ∀ ⦃α : H → k⦄ ⦃x : L⦄, x ∈ rootSpace H α → ∀ h : H, ⁅(h : L),x⁆ = α h • x

def Regular (h : H) : Prop := ∀ α : Roots H, α.val h ≠ 0

structure Chamber where
  grade : (H → k) →+ ℚ
  separates : ∀ α : Roots H, grade α.val ≠ 0

variable [FiniteDimensional k L]

omit [FiniteDimensional k L] in
theorem root_of_ne {α : H → k} {x : L} (hx : x ∈ rootSpace H α) (hn : x ≠ 0) :
    rootSpace H α ≠ ⊥ := by
  intro h
  rw [h,LieSubmodule.mem_bot] at hx
  exact hn hx

theorem zero_on_cartan (D : Diagonal H) {x y : L} (hx : x ∈ H) (hy : y ∈ H) :
    ⁅x,y⁆ = 0 := by
  have h : y ∈ rootSpace H 0 := by rw [rootSpace_zero_eq]; exact hy
  simpa using D h ⟨x,hx⟩

variable [CharZero k]

theorem chamber_exists : Nonempty (Chamber H) := by
  let E := Module.Dual ℚ (H → k)
  let q : Roots H → E →ₗ[ℚ] ℚ := fun α => Module.Dual.eval ℚ (H → k) α.val
  have proper (α : Roots H) : LinearMap.ker (q α) ≠ ⊤ := by
    have hx : (α.val : H → k) ∉ (⊥ : Submodule ℚ (H → k)) := α.property
    obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    exact fun e => hf (DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) f)
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun α => LinearMap.ker (q α)) proper
  exact ⟨⟨v.toAddMonoidHom,hv⟩⟩

theorem regular_exists [LinearWeights k H L] : ∃ h : H, Regular H h := by
  let q : Roots H → H →ₗ[k] k := fun α => Weight.toLinear k H L α.val
  have proper (α : Roots H) : LinearMap.ker (q α) ≠ ⊤ := by
    intro e
    exact α.property (funext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) x)
  exact Submodule.exists_forall_notMem_of_forall_ne_top _ proper

theorem killing_diagonal [IsKilling k L] [IsTriangularizable k H L] : Diagonal H :=
  fun _ _ hx h => IsKilling.lie_eq_smul_of_mem_rootSpace hx h

end
end Commuting.Flag
