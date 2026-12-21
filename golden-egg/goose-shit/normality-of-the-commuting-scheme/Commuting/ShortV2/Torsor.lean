import Commuting.Etale.Criterion

/-! A nonzero detected value suffices for injectivity after localization.
The projection kernel annihilates that value. Over the normal chart this
forces the localized kernel to vanish. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable (k : Type*) [Field k] [IsAlgClosed k] {R S W : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra k S] [Algebra.FiniteType k S] [Algebra.IsIntegral R S]
    [Group W] [IsDomain S] (d : R) [IsDomain (Localization.Away d)]
    [IsIntegrallyClosed (Localization.Away d)] (σ : W →* (S ≃ₐ[R] S))

theorem cover_of_annihilator (bir : RationalFixed σ) (hf : FreeOver k d σ)
    (hd : algebraMap R S d ≠ 0) (a : R) (ha : algebraMap R S a ≠ 0)
    (ann : ∀ x : R, algebraMap R S x = 0 → x * a = 0) :
    Cover (localized d σ) := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have hin := IsLocalization.injective (Over S d) hm
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (Over S d) hm
  let i := algebraMap R (Localization.Away d)
  let j := algebraMap S (Over S d)
  have inj : Function.Injective (algebraMap (Localization.Away d) (Over S d)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n,b,hb⟩ := Away.surj d x
    have hz : algebraMap R S b = 0 := by
      apply hin
      rw [← base_apply,← hb,map_mul,hx,zero_mul,map_zero]
    have hn : i a ≠ 0 := by
      intro h
      apply ha
      apply hin
      rw [← base_apply,show algebraMap R (Localization.Away d) a = 0 from h,map_zero,map_zero]
    apply ((Away.algebraMap_isUnit d (S := Localization.Away d)).pow n).mul_left_cancel
    rw [mul_comm,hb,mul_zero]
    exact (mul_eq_zero.mp (show i b * i a = 0 by rw [← map_mul,ann b hz,map_zero])).resolve_right hn
  refine ⟨inj,?_,free_of_points k d σ hf⟩
  intro b hb
  obtain ⟨n,z,hz⟩ := Away.surj (algebraMap R S d) b
  have fix (w : W) : σ w z = z := by
    apply hin
    rw [← localized_apply d σ,← hz,map_mul,hb,map_pow,localized_apply,AlgEquiv.commutes]
  obtain ⟨u,c,hu,he⟩ := bir z fix
  have hint : IsIntegral (Localization.Away d) (j z) :=
    IsIntegral.map_of_comp_eq i j (RingHom.ext (base_apply S d)) (Algebra.IsIntegral.isIntegral z)
  obtain ⟨x,hx⟩ := descend inj (j z) hint (i u) (i c)
    (by unfold i; rw [base_apply]; exact (map_ne_zero_iff _ hin).mpr hu)
    (by unfold i j; rw [base_apply,base_apply,← map_mul,he])
  obtain ⟨y,hy⟩ := ((Away.algebraMap_isUnit d (S := Localization.Away d)).pow n).exists_right_inv
  refine ⟨x * y,?_⟩
  rw [map_mul,hx,← hz,← base_apply,← map_pow,mul_assoc,← map_mul,hy,map_one,mul_one]

end
end Commuting.Torsor
