import Commuting.Reductive.Cocycle
import Commuting.Reductive.Quotient
import Mathlib.LinearAlgebra.Projection

/-! Central extensions of Killing Lie algebras. The canonical complement
to the centre is the derived algebra. -/
namespace Commuting.Reductive
open Module LieAlgebra LieModule
noncomputable section
variable (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]

abbrev Z := (center k L).toSubmodule
abbrev D := (derivedSeries k L 1).toSubmodule

theorem bracket (x y : L) : ⁅x,y⁆ ∈ D k L :=
  LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

theorem derived_span : D k L = Submodule.span k {x | ∃ y z : L, ⁅y,z⁆ = x} := by
  change LieSubmodule.toSubmodule ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ = _
  simp only [LieSubmodule.lieIdeal_oper_eq_linear_span',LieSubmodule.mem_top,true_and]

def lift : Q k L →ₗ[k] L :=
  ((p k L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (p_surjective k L))).choose

@[simp] theorem p_lift (x : Q k L) : p k L (lift k L x) = x :=
  LinearMap.congr_fun ((p k L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (p_surjective k L))).choose_spec x

theorem lift_left (x y : L) : ⁅lift k L (p k L x),y⁆ = ⁅x,y⁆ := by
  have h := commutes k L (lift k L (p k L x)-x) y (by rw [map_sub,p_lift,sub_self])
  rwa [sub_lie,sub_eq_zero] at h

theorem lift_right (x y : L) : ⁅x,lift k L (p k L y)⁆ = ⁅x,y⁆ := by
  rw [← lie_skew,lift_left,lie_skew]

variable {k L} (f : Dual k L)

def extensionForm : LinearMap.BilinForm k (Q k L) where
  toFun x := {
    toFun := fun y => f ⁅lift k L x,lift k L y⁆
    map_add' := fun a b => by rw [map_add,lie_add,map_add]
    map_smul' := fun r y => by rw [map_smul,lie_smul,map_smul]; rfl }
  map_add' x y := by ext z; simp [add_lie]
  map_smul' r x := by ext z; simp [smul_lie]

theorem extension_eval (x y : L) :
    extensionForm f (p k L x) (p k L y) = f ⁅x,y⁆ := by
  change f ⁅lift k L (p k L x),lift k L (p k L y)⁆ = _
  rw [lift_left,lift_right]

theorem extension_cocycle : Cocycle (extensionForm f) := by
  intro x y z
  obtain ⟨x,rfl⟩ := p_surjective k L x
  obtain ⟨y,rfl⟩ := p_surjective k L y
  obtain ⟨z,rfl⟩ := p_surjective k L z
  rw [← p_lie,← p_lie,← p_lie,extension_eval,extension_eval,extension_eval,lie_lie,map_sub]

variable [FiniteDimensional k L] [IsKilling k (Q k L)]

theorem factors : ∃ l : Dual k (Q k L), ∀ x ∈ D k L, f x = l (p k L x) := by
  obtain ⟨l,hl⟩ := whitehead _ (extension_cocycle f)
  refine ⟨l,fun x hx => ?_⟩
  rw [derived_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    rw [p_lie,← hl,extension_eval]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul r a _ ha => rw [map_smul,map_smul,map_smul,ha]

variable (k L)

theorem disjoint : Disjoint (Z k L) (D k L) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hd
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro f
  obtain ⟨l,hl⟩ := factors f
  rw [hl _ hd,(p_eq_zero k L _).mpr hx,map_zero]

theorem surjective : (D k L).map (p k L) = ⊤ := by
  have he := congrArg LieSubmodule.toSubmodule (perfect k (Q k L))
  change D k (Q k L) = ⊤ at he
  apply top_unique
  rw [← he,derived_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨x,rfl⟩ := p_surjective k L x
  obtain ⟨y,rfl⟩ := p_surjective k L y
  exact ⟨_,bracket k L x y,rfl⟩

theorem complement : IsCompl (Z k L) (D k L) := by
  refine ⟨disjoint k L,codisjoint_iff.mpr (top_unique fun x _ => ?_)⟩
  have h : p k L x ∈ (D k L).map (p k L) := by rw [surjective]; trivial
  obtain ⟨y,hy,he⟩ := h
  exact Submodule.mem_sup.mpr ⟨x-y,(p_eq_zero k L _).mp (by rw [map_sub,he,sub_self]),
    y,hy,sub_add_cancel _ _⟩
end
end Commuting.Reductive
