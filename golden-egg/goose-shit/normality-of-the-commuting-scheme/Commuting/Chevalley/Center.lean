import Commuting.Flags.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The centre of a reductive Lie algebra can have positive dimension.
Use invariant linear forms in addition to adjoint weights. -/
namespace Commuting.Flag.Adjoint
open Module LieAlgebra LieModule
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    (A : Adjoint k L G)

def fixedLinear : Submodule k (Dual k L) where
  carrier := {f | ∀ (g : G) (x : L), f (A.act g x) = f x}
  add_mem' := by
    intro f h hf hh g x
    rw [LinearMap.add_apply,LinearMap.add_apply,hf,hh]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by intro c f hf g x; rw [LinearMap.smul_apply,LinearMap.smul_apply,hf]

def SeparatesCenter : Prop :=
  ∀ x ∈ center k L, (∀ l ∈ A.fixedLinear, l x = 0) → x = 0

variable (H : LieSubalgebra k L) [H.IsCartanSubalgebra] (D : Diagonal H)
    [FiniteDimensional k L] [IsTriangularizable k H L]

include D in
theorem weight_zero_center (x : H) (hx : ∀ α : Weight k H L, α x = 0) :
    (x:L) ∈ center k L := by
  intro y
  rw [← lie_skew]
  have hy : y ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  induction hy using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add,neg_add,ha,hb,zero_add]
  | mem α y hy =>
    by_cases hn : y = 0
    · simp [hn]
    have h : α x = 0 := hx ⟨α,root_of_ne H hy hn⟩
    rw [D hy,h,zero_smul,neg_zero]

variable {A} (S : A.SeparatesCenter)
include D S

theorem detects_center [CharZero k] (x : H)
    (hx : ∀ α : Weight k H L, α x = 0)
    (hc : ∀ l ∈ A.fixedLinear, l x = 0) : x = 0 :=
  Subtype.ext (S x (weight_zero_center H D x hx) hc)

theorem weight_span [CharZero k] :
    Submodule.span k (Set.range (Weight.toLinear k H L)) ⊔
      A.fixedLinear.map H.toSubmodule.subtype.dualMap = ⊤ := by
  refine Subspace.dualCoannihilator_dualAnnihilator_eq.symm.trans ?_
  rw [Submodule.dualAnnihilator_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rw [Submodule.mem_dualCoannihilator] at hx
  exact detects_center H D S x
    (fun α => hx _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self α))))
    (fun l hl => hx _ (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨l,hl,rfl⟩)))

theorem faithful_weights [CharZero k] : Function.Injective (A.moveWeight H D) := by
  intro w v h
  apply A.faithful
  apply LinearEquiv.ext
  intro t
  apply sub_eq_zero.mp
  apply detects_center H D S
  · intro α
    change Weight.toLinear k H L α (_ - _) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun f : Weight k H L → Weight k H L => f α t) h
  intro l hl
  obtain ⟨g,hg⟩ := A.realizes H w
  obtain ⟨f,hf⟩ := A.realizes H v
  change l ((A.action H w t:L) - (A.action H v t:L)) = 0
  rw [map_sub,← hg,← hf,hl g t,hl f t,sub_self]

theorem finite_center [CharZero k] : Finite (A.W H) :=
  Finite.of_injective _ (faithful_weights H D S)

end
end Commuting.Flag.Adjoint
