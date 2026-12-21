import Commuting.FormsV2.Restriction
import Commuting.FormsV2.Regular
import Commuting.FormsV2.Four

/-! Restriction yields regular sections over the full frame nerve. -/
namespace Commuting.FormsV2
open Module LieAlgebra GlobalDual Inner
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (e : Basis ι k L) (C : Flag.Chamber H) (q : ℕ) (i : Fin (q+1))

theorem regular_oneForm (w : E ι k) :
    Regular C q (fun p => oneForm e p.x p.y (p.frame i) w) := by
  apply Regular.dual
  intro v
  simp_rw [oneForm_apply]
  let f := fun a (p : P C q) => pairEval e p.x p.y (w a) * e.repr (p.frame i v) a
  have h : (∑ a, f a) ∈ poly C q := (poly C q).sum_mem fun a _ =>
    (poly C q).mul_mem (pair_regular e C q (w a)) (regular_act C q i false v (e.coord a))
  rw [show (∑ a, f a) = fun p => ∑ a, f a p from funext fun p => Finset.sum_apply p _ _] at h
  exact h

theorem eval_regular (r : ℕ) (w : low (Kg e) r) :
    Regular C q (fun p => eval e p i r w) :=
  Regular.power (fun p : P C q => oneForm e p.x p.y (p.frame i))
    (pair_regular e C q) (regular_oneForm e C q i) r ((wedgeIso e r).hom w)

end
end Commuting.FormsV2
