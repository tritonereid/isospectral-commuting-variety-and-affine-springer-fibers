import Commuting.Birational
import Commuting.GoingDown
import Mathlib.Algebra.CharZero.Infinite

namespace Commuting.Pencil
noncomputable section
variable {k V A R W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [CommRing A] [CommRing R] [Algebra k R] [Group W] [Fintype W]
    {σ : W →* (R ≃+* R)} {f : A →+* R}

/-- Replace a possibly non-reduced base by the actual image algebra. -/
def toRange (H : Pencil f σ k V) : Pencil f.range.subtype σ k V where
  left := H.left
  right := H.right
  scalars r := ⟨⟨_,H.scalars r⟩,rfl⟩
  fixed w := by
    rintro ⟨_,a,rfl⟩
    exact H.fixed w a
  generates U ha := H.generates U (fun a => ha (f.rangeRestrict a))
  descends v c d := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_,(Polynomial.lifts_iff_coeff_lifts _).mp (H.descends v c d) n⟩,rfl⟩

variable [IsDomain R] [Algebra A R] (H : Pencil (algebraMap A R) σ k V)

def lifted : W →* (Normalize.Ring R ≃ₐ[A] Normalize.Ring R) where
  toFun w := AlgEquiv.ofRingEquiv (f := Normalize.action σ w) (by
    intro a
    rw [IsScalarTower.algebraMap_apply A R (Normalize.Ring R),Normalize.action_base,H.fixed])
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (map_one (Normalize.action σ)) x
  map_mul' w v := AlgEquiv.ext fun x => DFunLike.congr_fun (map_mul (Normalize.action σ) w v) x

variable [CharZero k]
    (inj : Function.Injective (algebraMap A R))

include inj in
theorem birational : Birational (A := A) (B := ↥(invariants H.lifted)) (algebraMap A (invariants H.lifted)) := by
  intro b
  obtain ⟨a,c,ha,he⟩ := H.denominators inj b.val b.property
  exact ⟨a,c,ha,Subtype.ext he⟩

omit [CharZero k] in
include inj in
theorem injective : Function.Injective (algebraMap A (invariants H.lifted)) := by
  intro x y h
  exact inj (IsFractionRing.injective R (FractionRing R)
    (congrArg (fun z : invariants H.lifted => z.val.val) h))

variable [IsDomain A]
set_option maxHeartbeats 600000 in
/-- Gi 1.5.1(i), from the one-element orbit polynomials, with no
normality requirement on the reduced commuting algebra. -/
def normalizationIso (inj : Function.Injective (algebraMap A R)) :
    integralClosure A (FractionRing A) ≃ₐ[A] invariants H.lifted := by
  letI : IsIntegrallyClosed (Normalize.Ring R) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
  letI := normal_invariants H.lifted
  letI := H.integral
  letI : Algebra.IsIntegral A (Normalize.Ring R) := Algebra.IsIntegral.trans R
  letI : Algebra.IsIntegral A (invariants H.lifted) := Algebra.IsIntegral.of_injective (B := ↥(Normalize.Ring R)) (invariants H.lifted).val Subtype.val_injective
  exact Ginzburg.normalized_of_birational (H.injective inj) (H.birational inj)

omit [IsDomain A] in
theorem tame : IsUnit (Fintype.card W : invariants H.lifted) := by
  have h : IsUnit (Fintype.card W : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨a,ha⟩ := H.scalars (↑(Fintype.card W) : k)⁻¹
  refine isUnit_of_mul_eq_one _ (algebraMap A (invariants H.lifted) a) (Subtype.ext ?_)
  change (↑(Fintype.card W) : Normalize.Ring R) * algebraMap A (Normalize.Ring R) a = 1
  rw [IsScalarTower.algebraMap_apply A R (Normalize.Ring R),ha,← map_natCast
    (algebraMap R (Normalize.Ring R)),← map_mul,← map_natCast (algebraMap k R),← map_mul,
    mul_inv_cancel₀ h.ne_zero,map_one,map_one]

include H inj in
/-- Gi 1.3.5, with the CM result of Gi 1.3.4 upstairs. -/
theorem normalizationCM (cmX : CohenMacaulay (Normalize.Ring R)) :
    CohenMacaulay (integralClosure A (FractionRing A)) :=
  CohenMacaulay.of_equiv (H.normalizationIso inj).toRingEquiv
    (Ginzburg.fixed_cm H.lifted H.tame cmX)

end
end Commuting.Pencil
