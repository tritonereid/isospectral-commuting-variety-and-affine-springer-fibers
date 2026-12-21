import Commuting.Etale.Localization
import Commuting.Birational

/-! Descent of fixed sections over a normal open of a possibly
nonreduced base. The kernel of the global map can contain nilpotents. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsIntegrallyClosed A]
    [IsDomain B] [Algebra A B]

theorem descend (inj : Function.Injective (algebraMap A B)) (z : B)
    (hz : IsIntegral A z) (a c : A) (ha : algebraMap A B a ≠ 0)
    (he : algebraMap A B a * z = algebraMap A B c) :
    ∃ x : A, algebraMap A B x = z := by
  let L := FractionRing B
  let i := IsScalarTower.toAlgHom A B L
  have hi : Function.Injective i := IsFractionRing.injective B L
  have hf : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact hi.comp inj
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hf
  letI : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  let j := IsScalarTower.toAlgHom A (FractionRing A) L
  let u := algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) a
  have eu : j u = i z := by
    unfold u
    rw [map_div₀,j.commutes,j.commutes,← i.commutes,← i.commutes,
      div_eq_iff ((map_ne_zero_iff i hi).mpr ha),mul_comm,← map_mul,he]
  have hu : IsIntegral A u := (isIntegral_algHom_iff j j.injective).mp (eu.symm ▸ hz.map i)
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hu
  exact ⟨x,hi (by rw [i.commutes,← j.commutes,hx,eu])⟩

attribute [local instance] base
variable {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S]
    [Group W] (d : R) [IsDomain (Localization.Away d)]
    (nil : ∀ a : R, algebraMap R S a = 0 → IsNilpotent a)

include nil in
omit [IsDomain S] in
theorem away_ne : algebraMap R S d ≠ 0 := fun h =>
  (Away.algebraMap_isUnit d (S := Localization.Away d)).ne_zero
    ((nil d h).map (algebraMap R (Localization.Away d))).eq_zero

include nil in
theorem base_injective : Function.Injective (algebraMap (Localization.Away d) (Over S d)) := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors (away_ne d nil)
  have hin := IsLocalization.injective (Over S d) hm
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,a,ha⟩ := Away.surj d x
  have hz : algebraMap R S a = 0 := by
    apply hin
    rw [← base_apply,← ha,map_mul,hx,zero_mul,map_zero]
  apply ((Away.algebraMap_isUnit d (S := Localization.Away d)).pow n).mul_left_cancel
  rw [mul_comm,ha, mul_zero]
  exact ((nil a hz).map (algebraMap R (Localization.Away d))).eq_zero

def RationalFixed (σ : W →* (S ≃ₐ[R] S)) : Prop :=
  ∀ z : S, (∀ w, σ w z = z) → ∃ a c : R, algebraMap R S a ≠ 0 ∧
    algebraMap R S a * z = algebraMap R S c

variable [IsIntegrallyClosed (Localization.Away d)] [Algebra.IsIntegral R S]
    (σ : W →* (S ≃ₐ[R] S)) (bir : RationalFixed σ)

include nil bir in
theorem fixed_over (b : Over S d) (hb : ∀ w, localized d σ w b = b) :
    ∃ a : Localization.Away d, algebraMap (Localization.Away d) (Over S d) a = b := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors (away_ne d nil)
  have hin := IsLocalization.injective (Over S d) hm
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (Over S d) hm
  let i := algebraMap R (Localization.Away d)
  let j := algebraMap S (Over S d)
  obtain ⟨n,z,hz⟩ := Away.surj (algebraMap R S d) b
  have fix (w : W) : σ w z = z := by
    apply hin
    rw [← localized_apply d σ,← hz,map_mul,hb,map_pow,localized_apply,AlgEquiv.commutes]
  obtain ⟨a,c,ha,he⟩ := bir z fix
  have hint : IsIntegral (Localization.Away d) (j z) :=
    IsIntegral.map_of_comp_eq i j (RingHom.ext (base_apply S d)) (Algebra.IsIntegral.isIntegral z)
  obtain ⟨x,hx⟩ := descend (base_injective d nil) (j z) hint (i a) (i c)
    (by unfold i; rw [base_apply]; exact (map_ne_zero_iff _ hin).mpr ha)
    (by unfold i j; rw [base_apply,base_apply,← map_mul,he])
  obtain ⟨y,hy⟩ := ((Away.algebraMap_isUnit d (S := Localization.Away d)).pow n).exists_right_inv
  refine ⟨x * y,?_⟩
  rw [map_mul,hx,← hz,← base_apply,← map_pow, mul_assoc,← map_mul,hy,map_one,mul_one]

end
end Commuting.Torsor
