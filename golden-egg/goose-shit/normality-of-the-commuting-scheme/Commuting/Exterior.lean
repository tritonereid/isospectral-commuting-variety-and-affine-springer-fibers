import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Commuting.Coordinates

namespace Commuting.Exterior
open CategoryTheory ExteriorAlgebra
noncomputable section
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (d : Module.Dual R M)

abbrev contraction : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft d

theorem generator (m : M) (x : ExteriorAlgebra R M) :
    contraction d (ι R m * x) = d m • x - ι R m * contraction d x :=
  CliffordAlgebra.contractLeft_ι_mul d m x

theorem square (x : ExteriorAlgebra R M) : contraction d (contraction d x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft d x

theorem lowers {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n+1) M) :
    contraction d x ∈ ⋀[R]^n M := by
  induction n generalizing x with
  | zero =>
    rw [exteriorPower,zero_add,pow_one] at hx
    obtain ⟨m,rfl⟩ := hx
    rw [exteriorPower,pow_zero]
    exact Submodule.mem_one.mpr ⟨d m,(CliffordAlgebra.contractLeft_ι _ d m).symm⟩
  | succ n ih =>
    rw [exteriorPower,pow_succ'] at hx
    refine Submodule.mul_induction_on (C := fun z => contraction d z ∈ ⋀[R]^(n+1) M) hx ?_ ?_
    · intro m hm y hy
      obtain ⟨m,rfl⟩ := hm
      rw [generator]
      refine sub_mem (Submodule.smul_mem _ _ hy) ?_
      rw [exteriorPower,pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) (ih hy)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

def differential (n : ℕ) : (⋀[R]^(n+1) M) →ₗ[R] (⋀[R]^n M) :=
  ((contraction d).comp (⋀[R]^(n+1) M).subtype).codRestrict _ fun x => lowers d x.property

def terms (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) :=
  ModuleCat.of R (⋀[R]^n M)

def delta (n : ℕ) : terms R M (n+1) ⟶ terms R M n :=
  ModuleCat.ofHom (differential d n)

theorem dsq (n : ℕ) : delta d (n+1) ≫ delta d n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (square d x.val))

/-- Homological index n corresponds to cohomological degree -n in the paper. -/
def complex : ChainComplex (ModuleCat R) ℕ := ChainComplex.of _ (delta d) (dsq d)

variable (f : M →ₗ[R] N) (d' : Module.Dual R N) (hf : ∀ m, d' (f m) = d m)
include hf in
theorem natural {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    contraction d' (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (contraction d x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes]
    simp [contraction,CliffordAlgebra.contractLeft_algebraMap]
  | add x y _ _ _ ihx ihy => rw [map_add,map_add,ihx,ihy,map_add,map_add]
  | mem_mul m hm n y hy ih =>
    obtain ⟨m,rfl⟩ := hm
    rw [map_mul, map_apply_ι, generator, hf, ih, generator, map_sub,
      map_smul, map_mul, map_apply_ι]

theorem map_degree {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    ExteriorAlgebra.map f x ∈ ⋀[R]^n N := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes,exteriorPower,pow_zero]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  | add x y _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm n y hy ih =>
    obtain ⟨m,rfl⟩ := hm
    rw [map_mul, map_apply_ι, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

def restriction (n : ℕ) : terms R M n ⟶ terms R N n :=
  ModuleCat.ofHom (((ExteriorAlgebra.map f).toLinearMap.comp (⋀[R]^n M).subtype).codRestrict _
    (fun x => map_degree f x.property))

include hf in
def chainMap : complex d ⟶ complex d' :=
  ChainComplex.ofHom _ _ _ _ _ _ (restriction f) (fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (natural d f d' hf x.property)))

variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι₀]
    (e : Module.Basis ι₀ k L)
abbrev bracketComplex := complex (dMinusOne e)

end
end Commuting.Exterior
