import Commuting.Cech.Truncate

namespace Commuting.Cech
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {k : Type u} [CommRing k]

abbrev Chain (k : Type u) [CommRing k] := ChainComplex (ModuleCat.{u} k) ℕ

namespace Chain
variable (K : Chain k)

def cls : K.X 0 ⟶ K.homology 0 := K.pOpcycles 0 ≫ K.isoHomologyι₀.inv

theorem surj : Function.Surjective (cls K) := by
  rw [← ModuleCat.epi_iff_surjective]
  unfold cls
  infer_instance

theorem cls_zero (x : K.X 0) :
    cls K x = 0 ↔ ∃ z : K.X 1, K.d 1 0 z = x := by
  let S := ShortComplex.mk (K.d 1 0) (K.pOpcycles 0) (K.d_pOpcycles 1 0)
  have hs := S.exact_of_g_is_cokernel (K.opcyclesIsCokernel 1 0 (by simp))
  have h : Function.Injective K.isoHomologyι₀.inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hx
    apply (ShortComplex.moduleCat_exact_iff S).mp hs x
    exact h (hx.trans (map_zero _).symm)
  · rintro ⟨z,rfl⟩
    change K.isoHomologyι₀.inv ((K.d 1 0 ≫ K.pOpcycles 0) z) = 0
    rw [K.d_pOpcycles]
    exact map_zero _

theorem natural {K L : Chain k} (f : K ⟶ L) :
    cls K ≫ homologyMap f 0 = f.f 0 ≫ cls L := by
  rw [cls,cls,Category.assoc,ChainComplex.isoHomologyι₀_inv_naturality,← Category.assoc,
    HomologicalComplex.p_opcyclesMap,Category.assoc]

variable {V : Type u} [AddCommGroup V] [Module k V] (q : K.X 0 →ₗ[k] V)
    (hq : Function.Surjective q)
    (he : ∀ x, q x = 0 ↔ ∃ z : K.X 1, K.d 1 0 z = x)

include he in
theorem kernel : LinearMap.ker (cls K).hom = LinearMap.ker q := by
  ext x
  exact (cls_zero K x).trans (he x).symm

def identify : K.homology 0 ≃ₗ[k] V :=
  ((cls K).hom.quotKerEquivOfSurjective (surj K)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (kernel K q he)).trans
      (q.quotKerEquivOfSurjective hq))

set_option maxHeartbeats 800000 in
theorem identify_cls (x : K.X 0) : identify K q hq he (cls K x) = q x := by
  let e := (cls K).hom.quotKerEquivOfSurjective (surj K)
  have h : e.symm (cls K x) = Submodule.Quotient.mk x := e.symm_apply_apply (Submodule.Quotient.mk x)
  unfold identify
  rw [LinearEquiv.trans_apply,h]
  rfl

end Chain
end
end Commuting.Cech
