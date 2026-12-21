import Commuting.Koszul
import Mathlib.RingTheory.Regular.RegularSequence

namespace Commuting.Koszul
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex Submodule
open scoped Pointwise
noncomputable section
universe u
variable {R : Type u} [CommRing R] (z : R)

def modFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (QuotSMulTop z M)
  map f := ModuleCat.ofHom (QuotSMulTop.map z f.hom)
  map_id _ := ModuleCat.hom_ext (QuotSMulTop.map_id z _)
  map_comp f g := ModuleCat.hom_ext (QuotSMulTop.map_comp z g.hom f.hom)

instance : (modFunctor z).Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (map_add (QuotSMulTop.map z) f.hom g.hom)

/-- Degreewise restriction of a complex to z = 0. -/
abbrev modulo := (modFunctor z).mapHomologicalComplex (ComplexShape.up ℤ)

theorem mod_smul (a : R) (K : Complex R) :
    (modulo z).map (a • 𝟙 K) = a • 𝟙 ((modulo z).obj K) := by
  ext i : 1
  apply ModuleCat.hom_ext
  change QuotSMulTop.map z (a • (LinearMap.id : K.X i →ₗ[R] K.X i)) = a • LinearMap.id
  rw [map_smul,QuotSMulTop.map_id]

def reduce (K : Complex R) : K ⟶ (modulo z).obj K where
  f n := ModuleCat.ofHom (mkQ (z • (⊤ : Submodule R (K.X n))))
  comm' _ _ _ := rfl

instance (K : Complex R) : Epi (reduce z K) :=
  HomologicalComplex.epi_of_epi_f _ (fun _ => (ModuleCat.epi_iff_surjective _).mpr
    (mkQ_surjective _))

theorem reduce_zero (K : Complex R) : (z • 𝟙 K) ≫ reduce z K = 0 := by
  ext n x
  change mkQ (z • (⊤ : Submodule R (K.X n))) (z • x) = 0
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x,mem_top,rfl⟩

def reduceDesc {K L : Complex R} (f : K ⟶ L) (h : (z • 𝟙 K) ≫ f = 0) :
    (modulo z).obj K ⟶ L where
  f n := ModuleCat.ofHom (liftQ (z • (⊤ : Submodule R (K.X n))) (f.f n).hom (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact congrArg (fun g : K ⟶ L => g.f n y) h))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := mkQ_surjective (z • (⊤ : Submodule R (K.X i))) x
    exact congrArg (fun g : K.X i ⟶ L.X j => g y) (f.comm i j)

/-- Categorical cokernel agrees with the concrete termwise quotient. -/
def restrictIso (K : Complex R) : restrict z K ≅ (modulo z).obj K :=
  (cokernelIsCokernel (z • 𝟙 K)).coconePointUniqueUpToIso
    (CokernelCofork.IsColimit.ofπ' (reduce z K) (reduce_zero z K)
      (fun f h => ⟨reduceDesc z f h,by ext n x; rfl⟩))

end
end Commuting.Koszul
