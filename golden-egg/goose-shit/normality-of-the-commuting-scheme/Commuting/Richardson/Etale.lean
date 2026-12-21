import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Module.Projective

/-! Extending tangent vectors as derivations on an algebraic closure of
the function field. Only formal étaleness of localization and separable
field extension is needed. -/
namespace Commuting.Richardson
open KaehlerDifferential Module
noncomputable section
universe u
variable {k R S K : Type u} [Field k] [CommRing R] [CommRing S] [Field K]
    [Algebra k R] [Algebra k S] [Algebra k K] [Algebra S K] [IsScalarTower k S K]

theorem extend [Algebra.FormallyEtale S K] (d : Derivation k S K) :
    ∃ D : Derivation k K K, ∀ s, D (algebraMap S K s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale k S K
  let l := LinearMap.liftBaseChange K d.liftKaehlerDifferential
  refine ⟨(l.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D k K),fun s => ?_⟩
  change l (e.symm (KaehlerDifferential.D k K (algebraMap S K s))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,
    one_smul,Derivation.liftKaehlerDifferential_comp_D]

omit [IsScalarTower k S K] in
theorem descend (f : R →ₐ[k] S) (hf : Function.Surjective f)
    (l : R →ₗ[k] K) (h : ∀ p, f p = 0 → l p = 0)
    (mul : ∀ p q, l (p*q) = (f p) • l q + (f q) • l p) :
    ∃ d : Derivation k S K, ∀ p, d (f p) = l p := by
  obtain ⟨s,hs⟩ := f.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  have he (x : S) : f (s x) = x := LinearMap.congr_fun hs x
  have hd (p : R) : (l.comp s) (f p) = l p := by
    have hh := h (s (f p)-p) (by rw [map_sub,he,sub_self])
    rwa [map_sub,sub_eq_zero] at hh
  suffices hm : ∀ x y, (l.comp s) (x*y) = x • (l.comp s) y + y • (l.comp s) x from
    ⟨Derivation.mk' _ hm,hd⟩
  intro x y
  obtain ⟨x,rfl⟩ := hf x
  obtain ⟨y,rfl⟩ := hf y
  rw [← map_mul,hd,hd,hd,mul]

theorem etale_closure (S : Type u) [CommRing S] [IsDomain S] [CharZero S] :
    Algebra.FormallyEtale S (AlgebraicClosure (FractionRing S)) := by
  let F := FractionRing S
  let K := AlgebraicClosure F
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective S F)
  haveI := Algebra.FormallyEtale.of_isSeparable F K
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors S)
  exact Algebra.FormallyEtale.comp S F K

end
end Commuting.Richardson
