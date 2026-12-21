import Commuting.Roots.Centralizer
import Mathlib.Algebra.Lie.Derivation.Killing

/-! The degree-two trivial-coefficient case of Whitehead's lemma.
Using the Killing duality, the scalar cocycle equation is the Leibniz
rule. An inner derivation gives the required functional on brackets. -/
namespace Commuting.Reductive
open Module LieAlgebra LieModule Flag
noncomputable section
variable {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V]
    [FiniteDimensional k V] [IsKilling k V]
    (B : LinearMap.BilinForm k V)

def Cocycle : Prop :=
  ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆ - B y ⁅x,z⁆

def dualOp : Module.End k V := (killingDual k V).symm.toLinearMap.comp B

theorem dualOp_eq (x y : V) :
    traceForm k V V (dualOp B x) y = B x y :=
  LinearMap.congr_fun ((killingDual k V).apply_symm_apply (B x)) y

theorem leibniz (h : Cocycle B) (x y : V) :
    dualOp B ⁅x,y⁆ = ⁅x,dualOp B y⁆ - ⁅y,dualOp B x⁆ := by
  apply (killingDual k V).injective
  apply LinearMap.ext
  intro z
  change traceForm k V V _ z = traceForm k V V _ z
  rw [map_sub,LinearMap.sub_apply,traceForm_apply_lie_apply',traceForm_apply_lie_apply',
    dualOp_eq,dualOp_eq,dualOp_eq,h,neg_sub_neg]

def asDerivation (h : Cocycle B) : LieDerivation k V V :=
  ⟨dualOp B,leibniz B h⟩

theorem whitehead (h : Cocycle B) : ∃ f : Dual k V, ∀ x y : V, B x y = f ⁅x,y⁆ := by
  obtain ⟨z,hz⟩ := LieDerivation.IsKilling.exists_eq_ad (asDerivation B h)
  have he : ad k V z = dualOp B :=
    (LieDerivation.coe_ad_apply_eq_ad_apply (R := k) z).symm.trans
      (congrArg LieDerivation.toLinearMap hz)
  exact ⟨traceForm k V V z,fun x y => by
    rw [← dualOp_eq,← he,ad_apply,traceForm_apply_lie_apply]⟩

theorem perfect (k V : Type*) [Field k] [LieRing V] [LieAlgebra k V]
    [FiniteDimensional k V] [IsKilling k V] : derivedSeries k V 1 = ⊤ := by
  suffices hs : (derivedSeries k V 1).toSubmodule = ⊤ from
    eq_top_iff.mpr fun x _ => (show x ∈ (derivedSeries k V 1).toSubmodule from by rw [hs]; trivial)
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro l hl
  obtain ⟨x,rfl⟩ := (killingDual k V).surjective l
  have hc : x ∈ center k V := by
    intro y
    rw [← lie_skew,neg_eq_zero]
    apply (killingDual k V).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    change traceForm k V V ⁅x,y⁆ z = 0
    rw [traceForm_apply_lie_apply]
    exact (Submodule.mem_dualAnnihilator _).mp hl ⁅y,z⁆
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  rw [center_eq_bot,LieSubmodule.mem_bot] at hc
  rw [hc,map_zero]

end
end Commuting.Reductive
