import Commuting.PolynomialCM
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Regular.Flat

/-! If a module is regular for a list generating the maximal ideal,
the kernel of a finite free presentation still embeds after reduction
to the residue field. -/
namespace Commuting.Syzygy
open Function Submodule TensorProduct RingTheory.Sequence IsLocalRing
noncomputable section
variable {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}

theorem injective_mod (hi : Injective f) (he : Exact f g) (hs : Surjective g)
    {l : List R} (hr : IsWeaklyRegular Q l) :
    Injective (mapQ _ _ f (smul_top_le_comap_smul_top (Ideal.ofList l) f)) := by
  have h := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective R f).mpr hi) he hs hr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (h x).mp hx
  obtain ⟨a,rfl⟩ := mkQ_surjective _ z
  rw [mkQ_apply,mapQ_apply,LinearMap.zero_apply,Quotient.mk_zero]

theorem injective_tensor (hi : Injective f) (he : Exact f g) (hs : Surjective g)
    {I : Ideal R} {l : List R} (hl : Ideal.ofList l = I) (hr : IsWeaklyRegular Q l) :
    Injective (f.lTensor (R ⧸ I)) := by
  subst I
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective R M (R ⧸ Ideal.ofList l)
    Ideal.Quotient.mk_surjective z
  change (1 : R ⧸ Ideal.ofList l) ⊗ₜ[R] f x = 0 at hz
  change (1 : R ⧸ Ideal.ofList l) ⊗ₜ[R] x = 0
  rw [← quotTensorEquivQuotSMul_symm_mk,EmbeddingLike.map_eq_zero_iff] at hz ⊢
  apply injective_mod hi he hs hr
  rw [map_zero,mapQ_apply]
  exact hz

variable [IsNoetherianRing R] [Module.Finite R M]

theorem free_local [IsLocalRing R] {l : List R} (hl : Ideal.ofList l = maximalIdeal R)
    (hr : IsWeaklyRegular M l) : Module.Free R M := by
  obtain ⟨n,π,hπ⟩ := Module.Finite.exists_fin' R M
  have h := LinearMap.exact_subtype_ker_map π
  exact Module.free_of_lTensor_residueField_injective _ _ hπ h
    (injective_tensor Subtype.val_injective h hπ hl hr)

theorem projective (h : ∀ p : Ideal R, p.IsMaximal →
    ∃ l : List R, Ideal.ofList l = p ∧ IsWeaklyRegular M l) : Module.Projective R M := by
  letI := Module.finitePresentation_of_finite R M
  apply Module.projective_of_localization_maximal
  intro p hp
  let S := Localization.AtPrime p
  obtain ⟨l,hl,hr⟩ := h p hp
  have he : Ideal.ofList (l.map (algebraMap R S)) = maximalIdeal S := by
    rw [← Ideal.map_ofList,hl]
    exact Localization.AtPrime.map_eq_maximalIdeal
  haveI := free_local he (hr.of_isLocalizedModule S p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M))
  infer_instance

end
end Commuting.Syzygy
