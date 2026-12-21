import Commuting.Reductive.Form
import Commuting.Chevalley.Center

/-! A group action by Lie automorphisms fixing the centre preserves
the reductive form. Invariant linear forms separate the centre. -/
namespace Commuting.Flag.Adjoint
open LieAlgebra LieModule Module Reductive
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    (A : Adjoint k L G)

def FixesCenter : Prop := ∀ g : G, ∀ x ∈ center k L, A.act g x = x

theorem preserves_derived (g : G) (x : L) (hx : x ∈ Reductive.D k L) :
    A.act g x ∈ Reductive.D k L := by
  rw [derived_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,y,rfl⟩ := hx
    rw [LieEquiv.map_lie]
    exact bracket k L _ _
  | zero => rw [equiv_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [equiv_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [equiv_smul]; exact Submodule.smul_mem _ r hx

def onQ (g : G) : Module.End k (Q k L) :=
  (p k L).comp ((A.act g).toLinearEquiv.toLinearMap.comp (Reductive.lift k L))

variable {A} (c : A.FixesCenter)
include c

theorem onQ_p (g : G) (x : L) : A.onQ g (p k L x) = p k L (A.act g x) := by
  let y := Reductive.lift k L (p k L x)
  have he : p k L (y - x) = 0 := by rw [map_sub,p_lift,sub_self]
  have h : A.act g y - A.act g x = y - x := by
    have hx := c g _ ((p_eq_zero k L _).mp he)
    exact (map_sub (A.act g).toLinearEquiv y x).symm.trans hx
  change p k L (A.act g y) = _
  rw [← sub_eq_zero,← map_sub,h,he]

theorem onQ_inv (g : G) (x : Q k L) : A.onQ g⁻¹ (A.onQ g x) = x := by
  obtain ⟨x,rfl⟩ := p_surjective k L x
  rw [onQ_p c,onQ_p c,A.inv]

def onQuotient (g : G) : Q k L ≃ₗ⁅k⁆ Q k L where
  __ := A.onQ g
  invFun := A.onQ g⁻¹
  left_inv := onQ_inv c g
  right_inv x := by simpa using onQ_inv c g⁻¹ x
  map_lie' := by
    intro x y
    obtain ⟨x,rfl⟩ := p_surjective k L x
    obtain ⟨y,rfl⟩ := p_surjective k L y
    change A.onQ g _ = ⁅A.onQ g _,A.onQ g _⁆
    rw [← p_lie,onQ_p c,onQ_p c,onQ_p c,LieEquiv.map_lie,p_lie]

variable [FiniteDimensional k L] [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]
attribute [local instance] quotient_killing

theorem central_action (g : G) (x : L) : central k L (A.act g x) = central k L x := by
  have h : x ∈ Z k L ⊔ Reductive.D k L := by rw [(complement k L).sup_eq_top]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [equiv_add,c g a ha,map_add,map_add,(central_zero k L _).mpr (A.preserves_derived g b hb),
    (central_zero k L _).mpr hb]

theorem separates : A.SeparatesCenter := by
  intro z hz hl
  apply (Module.forall_dual_apply_eq_zero_iff k z).mp
  intro f
  let l := (f.comp (Z k L).subtype).comp (central k L)
  have h : l ∈ A.fixedLinear := fun g x =>
    congrArg (f.comp (Z k L).subtype) (central_action c g x)
  have he := hl l h
  change f (central k L (⟨z,hz⟩ : Z k L)) = 0 at he
  rw [central_left] at he
  exact he

theorem preserves (g : G) (x y : L) : form k L (A.act g x) (A.act g y) = form k L x y := by
  rw [form_apply,form_apply,central_action c,central_action c,← onQ_p c,← onQ_p c]
  exact congrArg (· + _) (killingForm_of_equiv_apply (onQuotient c g) (p k L x) (p k L y))

end
end Commuting.Flag.Adjoint
