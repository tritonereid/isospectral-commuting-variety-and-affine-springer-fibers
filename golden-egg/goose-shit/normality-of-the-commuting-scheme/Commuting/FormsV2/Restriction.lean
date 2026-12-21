import Commuting.FormsV2.AtPoint
import Commuting.FormsV2.Simplex
import Commuting.AlgebraV2.Bracket

/-! Restriction of ambient forms to Ad(gᵢ)𝔟 on every simplex.
The formula is independent of the choice of frame. -/
namespace Commuting.FormsV2
open Module LieAlgebra GlobalDual Inner Exterior
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [Fintype ι] {H : LieSubalgebra k L} [H.IsCartanSubalgebra] {C : Flag.Chamber H}
    {q m : ℕ} (e : Basis ι k L) (p : P C q) (i j : Fin (q+1))

abbrev P.frame (p : P C q) (i : Fin (q+1)) := inclusion ((Ad k L).act (p.g i)) C.b

def eval (r : ℕ) : low (Kg e) r →ₛₗ[(pairEval e p.x p.y).toRingHom] ↥(⋀[k]^r (Dual k C.b)) :=
  atPoint e p.x p.y (p.frame i) r

theorem eval_ordered (r : ℕ) (α : Fin r → Dual k L) :
    eval e p i r (wedgeIn e r (ordered e α)) =
      exteriorPower.ιMulti k r (fun n => (α n).comp (p.frame i)) :=
  atPoint_ordered e p.x p.y (p.frame i) r α

theorem eval_unit : (eval e p i 0 (kgUnit e).val).val = 1 := by
  change (atPoint e p.x p.y (p.frame i) 0 (wedgeIn e 0 (wedge e []))).val = 1
  rw [atPoint_in]
  exact map_one (Excess.semiExterior (oneForm e p.x p.y (p.frame i)))

theorem eval_δ (r : ℕ) (w : low (Kg e) (r+1)) :
    eval e p i r (δ (Kg e) r w) =
      differential (Dual.eval k C.b ⁅p.bx i,p.by' i⁆) r (eval e p i (r+1) w) := by
  apply atPoint_d
  change (Ad k L).act (p.g i)
    ⁅(Ad k L).act (p.g i)⁻¹ p.x,(Ad k L).act (p.g i)⁻¹ p.y⁆ = _
  rw [LieEquiv.map_lie,(Ad k L).inv',(Ad k L).inv']

theorem eval_pull (r : ℕ) (w : low (Kg e) r) :
    ExteriorAlgebra.map (p.borel i j).dualMap (eval e p i r w).val =
      (eval e p j r w).val := by
  apply atPoint_pull
  apply LinearMap.ext
  intro z
  change (Ad k L).act (p.g i) ((Ad k L).act ((p.g i)⁻¹ * p.g j) z) =
    (Ad k L).act (p.g j) z
  rw [← (Ad k L).mul,← mul_assoc,mul_inv_cancel,one_mul]

theorem eval_face (f : Fin (m+1) → Fin (q+1)) (l : Fin (m+1)) (r : ℕ) (w : low (Kg e) r) :
    eval e (P.pull f p) l r w = eval e p (f l) r w := rfl

end
end Commuting.FormsV2
