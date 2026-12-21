import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Killing
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The easy implication in the trace criterion for solvability.
Any product ρ([x,y])ρ(z) is nilpotent. We use Lie's theorem on
successive quotients, so no choice of a triangular basis is required. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
universe u v w
variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]

namespace Trace
variable (k) (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] (x y z : L)

def op : Module.End k V := toEnd k L V ⁅x,y⁆ * toEnd k L V z

theorem op_apply (m : V) : op k V x y z m = ⁅⁅x,y⁆,⁅z,m⁆⁆ := rfl

theorem on_weight (χ : L → k) (m : V) (hm : m ∈ weightSpace V χ) : op k V x y z m = 0 := by
  have h := (mem_weightSpace _ _).mp hm
  rw [op_apply,h z,lie_smul,lie_lie,h y,h x,lie_smul,lie_smul,h x,h y,
    smul_comm (χ y) (χ x),sub_self,smul_zero]

theorem on_quotient (N : LieSubmodule k L V) (i : ℕ) (m : V) :
    LieSubmodule.Quotient.mk' N (((op k V x y z)^i) m) =
      ((op k (V ⧸ N) x y z)^i) (LieSubmodule.Quotient.mk' N m) := by
  induction i with
  | zero => rfl
  | succ i hi =>
    rw [pow_succ',pow_succ' (op k (V ⧸ N) x y z),Module.End.mul_apply,
      Module.End.mul_apply,op_apply,op_apply,LieModuleHom.map_lie,LieModuleHom.map_lie,hi]

variable [CharZero k] [IsAlgClosed k] [IsSolvable L] [FiniteDimensional k V]

theorem nil (U : Type w) [AddCommGroup U] [Module k U] [LieRingModule L U] [LieModule k L U] [FiniteDimensional k U] : _root_.IsNilpotent (op k U x y z) := by
  cases subsingleton_or_nontrivial U with
  | inl h =>
    exact ⟨1,LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k L U
    let N := weightSpace U χ
    haveI : Nontrivial N := hχ
    obtain ⟨i,hi⟩ := nil (U ⧸ N)
    refine ⟨i+1,LinearMap.ext fun m => ?_⟩
    rw [pow_succ',Module.End.mul_apply]
    apply on_weight k U x y z χ
    rw [← LieSubmodule.Quotient.mk_eq_zero N,on_quotient,hi]
    rfl
termination_by finrank k U
decreasing_by
  have hp : 0 < finrank k N.toSubmodule := finrank_pos
  change finrank k (U ⧸ N.toSubmodule) < finrank k U
  have hq := N.toSubmodule.finrank_quotient_add_finrank
  omega

theorem zero : traceForm k L V ⁅x,y⁆ z = 0 := by
  rw [traceForm_apply_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (nil k x y z V)).eq_zero

end Trace

theorem solvable_orthogonal [CharZero k] [IsAlgClosed k] [FiniteDimensional k L]
    (S : LieSubalgebra k L) [IsSolvable S] {x y z : L}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : killingForm k L ⁅x,y⁆ z = 0 :=
  Trace.zero k L (⟨x,hx⟩ : S) ⟨y,hy⟩ ⟨z,hz⟩

end
end Commuting.Flag
