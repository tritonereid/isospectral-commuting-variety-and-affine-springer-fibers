import Commuting.Reductive.Form
import Commuting.Richardson.Lie.Gram

/-! Separate the central contribution from the Killing form. Both
contributions can be treated over any field of points. -/
namespace Commuting.Richardson
open LieAlgebra LieModule Module Reductive
noncomputable section
variable (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L]

theorem quotient_trace (x y : L) :
    traceForm k (Q k L) (Q k L) (p k L x) (p k L y) = traceForm k L L x y := by
  let f := (ad k L x).comp ((ad k L y).comp (Reductive.lift k L))
  have hl : f.comp (p k L) = (ad k L x).comp (ad k L y) := by
    apply LinearMap.ext
    intro v
    change ⁅x,⁅y,Reductive.lift k L (p k L v)⁆⁆ = ⁅x,⁅y,v⁆⁆
    rw [lift_right]
  have hr : (p k L).comp f =
      (ad k (Q k L) (p k L x)).comp (ad k (Q k L) (p k L y)) := by
    apply LinearMap.ext
    intro v
    change p k L ⁅x,⁅y,Reductive.lift k L v⁆⁆ = _
    rw [p_lie,p_lie,p_lift]; rfl
  change LinearMap.trace k _ ((ad k (Q k L) (p k L x)).comp (ad k (Q k L) (p k L y))) =
    LinearMap.trace k _ ((ad k L x).comp (ad k L y))
  rw [← hl,← hr,LinearMap.trace_comp_comm']

variable [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]

def centerForm : LinearMap.BilinForm k L := form k L - traceForm k L L

theorem center_zero (x y z : L) : centerForm k L ⁅x,y⁆ z = 0 := by
  rw [centerForm,LinearMap.sub_apply,LinearMap.sub_apply,form_apply,quotient_trace,
    central_lie,map_zero,LinearMap.zero_apply,add_zero,sub_self]

theorem form_zero (x y : L) : form k L y ⁅x,y⁆ = 0 := by
  have h := invariant k L y y x
  change form k L ⁅y,y⁆ x + form k L y ⁅y,x⁆ = 0 at h
  rw [lie_self,map_zero,LinearMap.zero_apply,zero_add,← lie_skew,map_neg,neg_eq_zero] at h
  exact h

end
end Commuting.Richardson
