import Commuting.Reductive.Diagonal

/-! The nondegenerate invariant symmetric form used on the flag fibres.
Use the quotient Killing form together with the scalar product in any
basis of the centre. -/
namespace Commuting.Reductive
open LieAlgebra LieModule Module Flag
noncomputable section
variable (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]

attribute [local instance] quotient_killing

def central : L →ₗ[k] Z k L := Submodule.linearProjOfIsCompl _ _ (complement k L)

theorem central_left (z : Z k L) : central k L z = z :=
  Submodule.linearProjOfIsCompl_apply_left _ _

theorem central_zero (x : L) : central k L x = 0 ↔ x ∈ D k L :=
  Submodule.linearProjOfIsCompl_apply_eq_zero_iff _

theorem central_lie (x y : L) : central k L ⁅x,y⁆ = 0 :=
  (central_zero k L _).mpr (bracket k L _ _)

def zForm := (finBasis k (Z k L)).toDualEquiv

omit [CharZero k] [IsAlgClosed k] [HasCentralRadical k L] in
theorem zForm_symm (x y : Z k L) : zForm k L x y = zForm k L y x := by
  let e := finBasis k (Z k L)
  have he : (zForm k L x : Dual k (Z k L)) = (zForm k L).toLinearMap.flip x := by
    apply e.ext
    intro i
    exact (e.toDual_apply_left _ _).trans (e.toDual_apply_right _ _).symm
  exact LinearMap.congr_fun he y

def form : LinearMap.BilinForm k L :=
  (traceForm k (Q k L) (Q k L)).compl₁₂ (p k L) (p k L) +
    (zForm k L).toLinearMap.compl₁₂ (central k L) (central k L)

theorem form_apply (x y : L) :
    form k L x y = traceForm k (Q k L) (Q k L) (p k L x) (p k L y) +
      zForm k L (central k L x) (central k L y) := rfl

theorem form_symm (x y : L) : form k L x y = form k L y x := by
  rw [form_apply,form_apply,traceForm_comm,zForm_symm]

theorem form_nondegenerate : (form k L).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have he (y : L) : form k L x y = 0 := LinearMap.congr_fun hx y
  have hz : central k L x = 0 := by
    apply (zForm k L).injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    have h := he y
    rw [form_apply,central_left,(p_eq_zero k L y).mpr y.property,map_zero,zero_add] at h
    exact h
  have hp : p k L x = 0 := by
    apply (killingDual k (Q k L)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := p_surjective k L y
    have h := he y
    rw [form_apply,hz,map_zero,LinearMap.zero_apply,add_zero] at h
    exact h
  exact Submodule.disjoint_def.mp (disjoint k L) x
    ((p_eq_zero k L _).mp hp) ((central_zero k L _).mp hz)

def dual := (form k L).toDual (form_nondegenerate k L)

theorem invariant : Invariant (dual k L) := by
  intro a x y
  change form k L ⁅a,x⁆ y + form k L x ⁅a,y⁆ = 0
  rw [form_apply,form_apply,central_lie,central_lie,map_zero,LinearMap.zero_apply,map_zero,
    add_zero,add_zero,p_lie,p_lie,traceForm_apply_lie_apply',neg_add_cancel]

end
end Commuting.Reductive
