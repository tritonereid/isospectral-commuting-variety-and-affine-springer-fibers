import Commuting.LemmaThree.Weight
import Commuting.Torsor.Comparison
import Commuting.Extraction

/-! Consequences of a trace identity after projection. In particular
the error on the base may be nilpotent. This still suffices to split. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable {k R S T W : Type*} [Field k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Group W] [Fintype W] {σ : W →* (S ≃ₐ[R] S)}
    {τ : W →* (T ≃ₐ[R] T)} (d : R)

def Formula (σ : W →* (S ≃ₐ[R] S)) (t : S →ₗ[R] R) (c : R) : Prop :=
  ∀ x, algebraMap R S (t x) = algebraMap R S c * ∑ w, σ w x

variable {t : S →ₗ[R] R} {c : R}

theorem local_formula (D : Cover (localized d σ)) (h : Formula σ t c) :
    restrict d t = algebraMap R (Localization.Away d) c • D.tr := by
  apply restrict_ext
  intro x
  apply D.injective
  rw [restrict_apply,base_apply,h,LinearMap.smul_apply,smul_eq_mul,map_mul,map_mul,base_apply,D.trace_eq]
  simp only [localized_apply,map_sum]

theorem of_local_formula [IsDomain S] (hd : algebraMap R S d ≠ 0)
    (D : Cover (localized d σ))
    (h : restrict d t = algebraMap R (Localization.Away d) c • D.tr) : Formula σ t c := by
  intro x
  apply IsLocalization.injective (Over S d) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  rw [← base_apply,← restrict_apply,h,LinearMap.smul_apply,smul_eq_mul,map_mul,base_apply,
    D.trace_eq]
  simp only [localized_apply,map_mul,map_sum]

theorem compare_formula [IsDomain T] (hd : algebraMap R T d ≠ 0)
    (D : Cover (localized d σ)) (E : Cover (localized d τ))
    (f : S →ₐ[R] T) (hf : ∀ w x, τ w (f x) = f (σ w x))
    (t : T →ₗ[R] R) (h : Formula σ (t.comp f.toLinearMap) c) : Formula τ t c := by
  have he := local_formula d D h
  rw [restrict_comp] at he
  apply of_local_formula d hd E
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (D.bijective E _ (overMap_action d f hf)).2 y
  rw [LinearMap.smul_apply,D.natural E _ (overMap_action d f hf)]
  exact DFunLike.congr_fun he x

variable [Algebra k R] [CharZero k]
include k in
theorem unit (nil : ∀ a : R, algebraMap R S a = 0 → IsNilpotent a)
    (h : Formula σ t c) (hc : IsUnit c) : IsUnit (t 1) := by
  have hn : IsNilpotent (t 1 - c * Fintype.card W) := by
    apply nil
    simp [h 1]
  have hk : IsUnit (Fintype.card W : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hw : IsUnit (Fintype.card W : R) := by simpa using hk.map (algebraMap k R)
  simpa using hn.isUnit_add_right_of_commute (hc.mul hw) (Commute.all _ _)

end
end Commuting.Torsor
