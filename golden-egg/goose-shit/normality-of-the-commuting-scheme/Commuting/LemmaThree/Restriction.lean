import Commuting.Etale.Maps
import Commuting.TracePairing
import Mathlib.RingTheory.Localization.BaseChange

/-! The actual restriction of a module-linear functional to D(d).
We allow nilpotents in R. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
variable (S) (d : R)

local instance tower : IsScalarTower R (Localization.Away d) (Over S d) :=
  IsScalarTower.of_algebraMap_eq (fun a => (base_apply S d a).symm)

theorem changeBase :
    IsBaseChange (Localization.Away d) (IsScalarTower.toAlgHom R S (Over S d)).toLinearMap := by
  rw [← isLocalizedModule_iff_isBaseChange (Submonoid.powers d),
    isLocalizedModule_iff_isLocalization,Algebra.algebraMapSubmonoid,Submonoid.map_powers]
  infer_instance

variable {S} (t : S →ₗ[R] R)

def restrict : Over S d →ₗ[Localization.Away d] Localization.Away d :=
  (changeBase S d).lift ((Algebra.linearMap R (Localization.Away d)).comp t)

theorem restrict_apply (x : S) :
    restrict d t (algebraMap S (Over S d) x) = algebraMap R (Localization.Away d) (t x) :=
  (changeBase S d).lift_eq ((Algebra.linearMap R (Localization.Away d)).comp t) x

theorem restrict_ext {M : Type*} [AddCommGroup M] [Module (Localization.Away d) M]
    {p q : Over S d →ₗ[Localization.Away d] M}
    (h : ∀ x, p (algebraMap S (Over S d) x) = q (algebraMap S (Over S d) x)) : p = q := by
  ext z
  obtain ⟨n,x,hx⟩ := Away.surj (algebraMap R S d) z
  let a := (algebraMap R (Localization.Away d) d)^n
  have ha : IsUnit a := (Away.algebraMap_isUnit _).pow _
  have he : a • z = algebraMap S (Over S d) x := by
    unfold a
    rw [Algebra.smul_def,map_pow,base_apply,mul_comm,hx]
  apply ha.smul_left_cancel.mp
  rw [← map_smul,← map_smul,he,h]

theorem restrict_comp (t : T →ₗ[R] R) (f : S →ₐ[R] T) :
    restrict d (t.comp f.toLinearMap) = (restrict d t).comp (overMap d f).toLinearMap := by
  apply restrict_ext
  intro x
  rw [restrict_apply,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,overMap_apply,restrict_apply]

def PerfectAt : Prop := Function.Surjective (TracePairing.pair (restrict d t))

theorem perfect_transfer (t : T →ₗ[R] R) (f : S →ₐ[R] T) (h : Function.Bijective (overMap d f))
    (ht : PerfectAt d t) : PerfectAt d (t.comp f.toLinearMap) := by
  let i := AlgEquiv.ofBijective (overMap d f) h
  intro q
  obtain ⟨a,ha⟩ := ht (q.comp i.symm.toLinearMap)
  refine ⟨i.symm a,?_⟩
  ext b
  change restrict d _ (i.symm a * b) = q b
  rw [restrict_comp,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  change restrict d t (i (i.symm a * b)) = q b
  rw [map_mul,i.apply_symm_apply]
  exact (DFunLike.congr_fun ha (i b)).trans (congrArg q (i.symm_apply_apply b))

end
end Commuting.Torsor
