import Commuting.Perfect
import Commuting.Leibniz

/-! Exterior multiplication, with the sign required by the unsigned
dual differential used in this project. -/
namespace Commuting.ShiftV2
open Module Exterior
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n i j : ℕ}

def factor (R : Type u) [CommRing R] : ℕ → Rˣ
  | 0 => 1
  | i+1 => factor R i * (-1)^i

def oriented (V : Volume R M n) (e : i+j=n) :
    (⋀[R]^i M) ≃ₗ[R] Dual R (⋀[R]^j M) :=
  (LinearEquiv.smulOfUnit (factor R i)).trans (V.perfect e)

theorem oriented_apply (V : Volume R M n) (e : i+j=n) (x : ⋀[R]^i M) (y : ⋀[R]^j M) :
    oriented V e x y = (factor R i).val * V.out (x.val*y.val) := by
  change V.perfect e ((factor R i).val • x) y = _
  rw [Volume.perfect_apply,Submodule.coe_smul_of_tower,smul_mul_assoc,map_smul,smul_eq_mul]

theorem oriented_comm (b : Basis (Fin n) R M) (V : Volume R M n)
    (f : Dual R M) (h : i+1+j=n) (x : ⋀[R]^(i+1) M) (y : ⋀[R]^(j+1) M) :
    oriented V h x (differential f j y) =
      oriented V (show i+(j+1)=n by omega) (differential f i x) y := by
  have p := pairing_closed f b (show i+1+(j+1) = Fintype.card (Fin n) + 1 by
    rw [Fintype.card_fin]; omega) x.property y.property
  rw [pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg,sub_eq_zero] at p
  rw [oriented_apply,oriented_apply]
  change (factor R (i+1)).val * V.out (x.val * contraction f y.val) =
    (factor R i).val * V.out (contraction f x.val * y.val)
  rw [p,map_smul,smul_eq_mul,factor,Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc]
  simp

end
end Commuting.ShiftV2
