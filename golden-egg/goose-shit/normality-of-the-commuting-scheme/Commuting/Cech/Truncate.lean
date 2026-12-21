import Commuting.Cech.BorelCohomology
import Commuting.Homology

/-! A nonnegative indexing of the good truncation in degrees ≤ 0
and restriction of scalars on the ambient Koszul complex. -/
namespace Commuting.Cech
open CategoryTheory ExteriorAlgebra
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T]

namespace Cover
variable (P : Cover k A T) (b : T)

def term : ℕ → ModuleCat.{u} k
  | 0 => ModuleCat.of k (LinearMap.ker P.endMap)
  | 1 => ModuleCat.of k (Minus A T)
  | 2 => ModuleCat.of k (A × A)
  | _+3 => ModuleCat.of k PUnit

def delta : ∀ n : ℕ, P.term (n+1) ⟶ P.term n
  | 0 => ModuleCat.ofHom (P.coreCycles b)
  | 1 => ModuleCat.ofHom P.topMap
  | _+2 => 0

theorem dsq : ∀ n : ℕ, P.delta b (n+1) ≫ P.delta b n = 0
  | 0 => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (P.square_top b) x))
  | 1 => Limits.zero_comp
  | _+2 => Limits.zero_comp

def trunc := ChainComplex.of P.term (P.delta b) (P.dsq b)

variable [IsDomain T]

def truncZero : (P.trunc b).homology 0 ≅ ModuleCat.of k P.HZero := by
  have e : (P.trunc b).d 1 0 = P.delta b 0 := ChainComplex.of_d _ _ _ 0
  refine (P.trunc b).isoHomologyι₀ ≪≫
    ((P.trunc b).opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
      (Limits.cokernelIsCokernel ((P.trunc b).d 1 0)) ≪≫ ?_
  rw [e]
  exact ModuleCat.cokernelIsoRangeQuotient _ ≪≫ (P.borelZeroEquiv b).toModuleIso

def truncCompare : (P.trunc b).homology 0 ≅ (P.borel b).complex.homology 0 :=
  P.truncZero b ≪≫ (P.borelZero b).symm

end Cover

namespace Ambient
variable (k : Type u) {R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] (d : Module.Dual R M)

def term (R M : Type u) [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] (n : ℕ) :=
  ModuleCat.of k (⋀[R]^n M)

def delta (n : ℕ) : term k R M (n+1) ⟶ term k R M n :=
  ModuleCat.ofHom ((Exterior.differential d n).restrictScalars k)

theorem dsq (n : ℕ) : delta k d (n+1) ≫ delta k d n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Exterior.square d x.val))

def complex := ChainComplex.of (term k R M) (delta k d) (dsq k d)

end Ambient
end
end Commuting.Cech
