import Mathlib.RingTheory.Localization.Away.Basic

/-! Extension of an action over R to the inverse image of the open D(d). -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] (d : R)
abbrev Over := Localization.Away (algebraMap R S d)

def base : Algebra (Localization.Away d) (Over S d) :=
  (Away.lift d (g := (algebraMap S (Over S d)).comp (algebraMap R S))
    (Away.algebraMap_isUnit (S := Over S d) (algebraMap R S d))).toAlgebra

attribute [local instance] base

theorem base_apply (a : R) :
    algebraMap (Localization.Away d) (Over S d) (algebraMap R (Localization.Away d) a) =
      algebraMap S (Over S d) (algebraMap R S a) :=
  Away.lift_eq d (g := (algebraMap S (Over S d)).comp (algebraMap R S))
    (Away.algebraMap_isUnit (S := Over S d) (algebraMap R S d)) _

variable {S} {W : Type*} [Group W] (σ : W →* (S ≃ₐ[R] S))

def acted (w : W) : S →+* Over S d :=
  (algebraMap S (Over S d)).comp (σ w).toAlgHom.toRingHom

theorem acted_unit (w : W) : IsUnit (acted d σ w (algebraMap R S d)) := by
  change IsUnit (algebraMap S (Over S d) (σ w (algebraMap R S d)))
  rw [AlgEquiv.commutes]
  exact Away.algebraMap_isUnit _

def liftHom (w : W) : Over S d →+* Over S d :=
  Away.lift _ (acted_unit d σ w)

theorem lift_apply (w : W) (z : S) :
    liftHom d σ w (algebraMap S (Over S d) z) = algebraMap S (Over S d) (σ w z) :=
  Away.lift_eq (algebraMap R S d) (acted_unit d σ w) z

theorem lift_one : liftHom d σ 1 = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S d))
  ext z
  rw [RingHom.comp_apply,lift_apply,map_one]
  rfl

theorem lift_mul (g h : W) : liftHom d σ (g*h) = (liftHom d σ g).comp (liftHom d σ h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S d))
  ext z
  simp only [RingHom.comp_apply,lift_apply,map_mul]
  rfl

theorem lift_base (w : W) :
    (liftHom d σ w).comp (algebraMap (Localization.Away d) (Over S d)) =
      algebraMap (Localization.Away d) (Over S d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext a
  simp only [RingHom.comp_apply,base_apply,lift_apply,AlgEquiv.commutes]

def localized : W →* (Over S d ≃ₐ[Localization.Away d] Over S d) where
  toFun w := {
    __ := liftHom d σ w
    invFun := liftHom d σ w⁻¹
    left_inv x := DFunLike.congr_fun (show (liftHom d σ w⁻¹).comp (liftHom d σ w) =
      RingHom.id _ by rw [← lift_mul,inv_mul_cancel,lift_one]) x
    right_inv x := DFunLike.congr_fun (show (liftHom d σ w).comp (liftHom d σ w⁻¹) =
      RingHom.id _ by rw [← lift_mul,mul_inv_cancel,lift_one]) x
    commutes' a := DFunLike.congr_fun (lift_base d σ w) a }
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (lift_one d σ) x
  map_mul' g h := AlgEquiv.ext fun x => DFunLike.congr_fun (lift_mul d σ g h) x

theorem localized_apply (w : W) (z : S) :
    localized d σ w (algebraMap S (Over S d) z) = algebraMap S (Over S d) (σ w z) :=
  lift_apply d σ w z
end
end Commuting.Torsor
