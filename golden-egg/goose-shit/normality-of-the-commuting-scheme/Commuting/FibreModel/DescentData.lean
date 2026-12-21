import Commuting.FibreModel.Product
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! Descending generation and relations from a principal open.
No compatibility of the local module identification with products
or units is used. -/
namespace Commuting.FibreModel
open Module
noncomputable section
universe u v w t

structure DescentData {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Type v) [AddCommGroup M] [Module R M] (d : R) where
  generator : Generator R M d
  onto : Function.Surjective φ
  ann : ∀ r, φ r = 0 → ∀ x : M, r • x = 0
  nontrivial : Nontrivial M

namespace DescentData
variable {R : Type u} {M : Type v} {S : Type w} {L : Type t}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] (φ : R →+* S) (d : R)
    [CommRing L] [Nontrivial L] [Algebra S L] [IsLocalization.Away (φ d) L] [Module R L]
    (hφ : Function.Surjective φ) (hd : IsSMulRegular M d) (j : M →ₗ[R] L)
    [IsLocalizedModule (.powers d) j]
    (compat : ∀ r : R, ∀ x : L, r • x = algebraMap S L (φ r) * x)

include hd hφ j compat in
theorem of_localization : Nonempty (DescentData φ M d) := by
  have hj : Function.Injective j := by
    apply (IsLocalizedModule.injective_iff_isRegular (.powers d) j).mpr
    intro s
    change IsSMulRegular M s.val
    obtain ⟨n,hn⟩ := s.property
    rw [← hn]
    exact hd.pow n
  obtain ⟨⟨v,s⟩,hv⟩ := IsLocalizedModule.surj (.powers d) j 1
  change s.val • (1 : L) = j v at hv
  have hv' : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    have hy := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units j s)).1
    exact one_ne_zero (hy (hv.trans (show s.val • (0 : L) = 0 from smul_zero _).symm))
  refine ⟨⟨⟨hd,v,?_⟩,hφ,?_,⟨v,0,hv'⟩⟩⟩
  · intro x
    obtain ⟨k,hk⟩ := s.property
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (φ d) (j x)
    obtain ⟨r,rfl⟩ := hφ a
    refine ⟨n+k,r,hj ?_⟩
    rw [map_smul,map_smul,← hv,← hk,compat,compat,compat,mul_one,map_pow,map_pow,
      map_pow,map_pow,pow_add,← ha,mul_right_comm,mul_comm _ (j x)]
  · intro r hr x
    apply hj
    rw [map_smul,compat,hr,map_zero,zero_mul,map_zero]

end DescentData
end
end Commuting.FibreModel
