import Commuting.Isospectral

namespace Commuting
noncomputable section
namespace Normalize
variable {R W : Type*} [CommRing R] [IsDomain R] [Group W]
abbrev Ring (R : Type*) [CommRing R] := integralClosure R (FractionRing R)
def fieldLift (f : R ≃+* R) : FractionRing R ≃+* FractionRing R :=
  IsFractionRing.ringEquivOfRingEquiv f

omit [IsDomain R] in
theorem on_base (f : R ≃+* R) (a : R) :
    fieldLift f (algebraMap R (FractionRing R) a) = algebraMap R _ (f a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap f a

omit [IsDomain R] in
theorem lift_integral (f : R ≃+* R) (x : Ring R) : IsIntegral R (fieldLift f x) :=
  IsIntegral.map_of_comp_eq f.toRingHom (fieldLift f).toRingHom
    (RingHom.ext fun a => (on_base f a).symm) x.property

def lift (f : R ≃+* R) : Ring R →+* Ring R where
  toFun x := ⟨_,lift_integral f x⟩
  map_zero' := Subtype.ext (map_zero (fieldLift f))
  map_one' := Subtype.ext (map_one (fieldLift f))
  map_add' x y := Subtype.ext (map_add (fieldLift f) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (fieldLift f) x.val y.val)

theorem lift_one (x : Ring R) : lift (1 : R ≃+* R) x = x := by
  have he : (fieldLift (1 : R ≃+* R)).toRingHom = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := R) (fun a => on_base 1 a)
  exact Subtype.ext (DFunLike.congr_fun he x.val)

theorem lift_mul (f g : R ≃+* R) (x : Ring R) :
    lift (f * g) x = lift f (lift g x) := by
  have he : (fieldLift (f*g)).toRingHom =
      (fieldLift f).toRingHom.comp (fieldLift g).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro a
    change fieldLift (f*g) _ = fieldLift f (fieldLift g _)
    rw [on_base,on_base,on_base]
    rfl
  exact Subtype.ext (DFunLike.congr_fun he x.val)

def action (σ : W →* (R ≃+* R)) : W →* (Ring R ≃+* Ring R) where
  toFun w := {
    __ := lift (σ w)
    invFun := lift (σ w⁻¹)
    left_inv := fun x => by change lift (σ w⁻¹) (lift (σ w) x) = x; rw [← lift_mul, ← map_mul,inv_mul_cancel,map_one,lift_one]
    right_inv := fun x => by change lift (σ w) (lift (σ w⁻¹) x) = x; rw [← lift_mul, ← map_mul,mul_inv_cancel,map_one,lift_one] }
  map_one' := by
    ext x
    change (lift (σ 1) x).val = x.val
    rw [map_one,lift_one]
  map_mul' w v := by
    ext x
    change (lift (σ (w*v)) x).val = (lift (σ w) (lift (σ v) x)).val
    rw [map_mul,lift_mul]

theorem action_base (σ : W →* (R ≃+* R)) (w : W) (a : R) :
    action σ w (algebraMap R (Ring R) a) = algebraMap R (Ring R) (σ w a) :=
  Subtype.ext (on_base (σ w) a)
end Normalize
end
end Commuting
