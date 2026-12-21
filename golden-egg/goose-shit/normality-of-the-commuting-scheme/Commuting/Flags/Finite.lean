import Commuting.Flags.Sheets

/-! Finiteness of the normalizer quotient for a semisimple Lie
algebra. We embed it into the functions on a finite set of weights. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    (A : Adjoint k L G) (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    [FiniteDimensional k L] (D : Diagonal H)

namespace Adjoint
def moveWeight (w : A.W H) (α : Weight k H L) : Weight k H L where
  toFun t := α (A.action H w t)
  genWeightSpace_ne_bot' := by
    obtain ⟨g,hg⟩ := A.realizes H w
    obtain ⟨x,hx,hne⟩ := α.exists_ne_zero
    refine root_of_ne H (x := A.act g.val⁻¹ x) ?_ (fun h => hne ((equiv_zero_iff _).mp h))
    apply weightSpace_le_genWeightSpace L _
    rw [mem_weightSpace]
    intro t
    change ⁅(t:L),A.act g.val⁻¹ x⁆ = α (A.action H w t) • A.act g.val⁻¹ x
    apply inj (A.act g)
    rw [LieEquiv.map_lie,A.inv',equiv_smul,A.inv',hg]
    exact D hx _

theorem moveWeight_apply (w : A.W H) (α : Weight k H L) (t : H) :
    A.moveWeight H D w α t = α (A.action H w t) := rfl

include D in
theorem regular_action (w : A.W H) (t : H) (ht : Regular H t) :
    Regular H (A.action H w t) := by
  intro α
  let β := A.moveWeight H D w α.val
  have hβ : (β : H → k) ≠ 0 := by
    intro he
    apply α.property
    ext x
    obtain ⟨y,rfl⟩ := (A.action H w).surjective x
    exact congrFun he y
  exact ht ⟨β,hβ⟩

variable [IsTriangularizable k H L] [IsKilling k L]

theorem detects {x y : H} (h : ∀ α : Weight k H L, α x = α y) : x = y := by
  have h₁ : x - y ∈ ⨅ α : Weight k H L, α.ker := by
    rw [Submodule.mem_iInf]
    intro α
    change Weight.toLinear k H L α (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact h α
  rw [IsKilling.iInf_ker_weight_eq_bot,Submodule.mem_bot,sub_eq_zero] at h₁
  exact h₁

theorem weight_faithful : Function.Injective (A.moveWeight H D) := by
  intro w v e
  apply A.faithful
  apply LinearEquiv.ext
  intro t
  exact detects H fun α => congrArg (fun f : Weight k H L → Weight k H L => f α t) e

include D in
theorem finite : Finite (A.W H) :=
  Finite.of_injective _ (A.weight_faithful H D)

end Adjoint

namespace Chamber
variable {H} (C : Chamber H) [CharZero k] [IsKilling k L] [IsTriangularizable k H L]
    (E : C.Exponentials A)

include E in
theorem cardinality (x y : L) (p : OpenPair A H x y) :
    Finite (A.W H) ∧ Finite (C.Fibre A x y) ∧
      Nat.card (C.Fibre A x y) = Nat.card (A.W H) := by
  letI := A.finite H (killing_diagonal H)
  obtain ⟨e⟩ := C.fibre_open A (killing_diagonal H) (killing_invariant k L) E x y p
  exact ⟨inferInstance,Finite.of_equiv _ e,Nat.card_congr e.symm⟩

end Chamber
end
end Commuting.Flag
