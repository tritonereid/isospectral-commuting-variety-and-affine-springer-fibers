import Commuting.DepthProof.Minus
import Commuting.Cech.Identify
import Commuting.Scale
import Commuting.Roots.Fibre
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Polynomial Koszul complexes on a flag. All cochains use exterior
degree p for the cohomological index -p. Maps act semilinearly over their
coefficient rings and linearly on the underlying complexes over k. -/
namespace Commuting.BidegreeV2
open CategoryTheory Module Exterior ExteriorAlgebra Excess
noncomputable section
universe u
variable {k R S M N : Type u} [Field k] [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

theorem contraction_map {f : R →+* S} (g : M →ₛₗ[f] N)
    {d : Dual R M} {d' : Dual S N} (h : ∀ x, d' (g x) = f (d x))
    {p : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) :
    contraction d' (semiExterior g x) = semiExterior g (contraction d x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [semi_algebra,contraction,contraction,CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add x y _ _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mem_mul m hm n y hy ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul,semi_ι,generator,generator,h,ih,map_sub,semi_smul,map_mul,semi_ι]

theorem semi_comp {T P U Q : Type u} [CommRing U] [AddCommGroup Q] [Module U Q] [CommRing T] [AddCommGroup P] [Module T P]
    {f : R →+* S} {g : S →+* T} {f' : R →+* U} {g' : U →+* T}
    (a : M →ₛₗ[f] N) (b : N →ₛₗ[g] P) (c : M →ₛₗ[f'] Q) (e : Q →ₛₗ[g'] P)
    (h : ∀ x, g (f x) = g' (f' x)) (d : ∀ x, b (a x) = e (c x))
    (x : ExteriorAlgebra R M) :
    semiExterior b (semiExterior a x) = semiExterior e (semiExterior c x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [semi_algebra,semi_algebra,semi_algebra,semi_algebra,h]
  | ι x => rw [semi_ι,semi_ι,semi_ι,semi_ι,d]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

variable [Algebra k R] [Algebra k S] [Module k M] [IsScalarTower k R M]
    [Module k N] [IsScalarTower k S N]
    (f : R →ₐ[k] S) (g : M →ₛₗ[f.toRingHom] N)

def power (p : ℕ) : (⋀[R]^p M) →ₗ[k] (⋀[S]^p N) where
  toFun := semiPower g p
  map_add' := map_add _
  map_smul' a x := by
    rw [← IsScalarTower.algebraMap_smul R a x,map_smulₛₗ]
    change f (algebraMap k R a) • _ = a • _
    rw [f.commutes,IsScalarTower.algebraMap_smul]

def chain (d : Dual R M) (d' : Dual S N) (h : ∀ x, d' (g x) = f (d x)) :
    Cech.Ambient.complex k d ⟶ Cech.Ambient.complex k d' :=
  ChainComplex.ofHom _ _ _ _ _ _ (fun n => ModuleCat.ofHom (power f g n))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (contraction_map g (d := d) (d' := d') h x.property)))

end
end Commuting.BidegreeV2
