import Commuting.FibreModel.Split
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! Exactness of the augmented Čech rows is local on the affine
base. Over each element of a principal refinement one index suffices
for all the intersections. -/
namespace Commuting.FibreModel.Nerve
open Finset
noncomputable section
universe u v w w'
variable {R : Type u} [CommRing R] {I : Type v}
    (P : Nerve.{u,v,w} R I) (Q : Nerve.{u,v,w'} R I) (S : Submonoid R)

/-- Restrict all intersections to a localization of the base. -/
structure Localizes where
  leg : ∀ s, P.M s →ₗ[R] Q.M s
  comm : ∀ s t (h : s ⊆ t) x,
    leg t (P.res s t h x) = Q.res s t h (leg s x)
  localized : ∀ s, IsLocalizedModule S (leg s)

namespace Localizes
variable {P Q S} (f : Localizes P Q S)

def sections : P.Sections →ₗ[R] Q.Sections :=
  LinearMap.pi fun s => (f.leg s).comp (LinearMap.proj s)

theorem sections_apply (x : P.Sections) (s : Finset I) : f.sections x s = f.leg s (x s) := rfl

variable [Fintype I] [LinearOrder I]

instance sections_localizes : IsLocalizedModule S f.sections :=
  letI := f.localized
  IsLocalizedModule.pi S f.leg

omit [Fintype I] in
theorem part_comm (x : P.Sections) (i : I) :
    f.sections (P.part i x) = Q.part i (f.sections x) := by
  funext s
  rw [sections_apply]
  by_cases h : i ∈ s
  · rw [part_mem _ _ h,part_mem _ _ h,map_smul,f.comm,sections_apply]
  rw [part_notMem _ _ h,part_notMem _ _ h,map_zero]

theorem boundary_comm (x : P.Sections) :
    f.sections (P.boundary x) = Q.boundary (f.sections x) := by
  rw [boundary_apply,map_sum,boundary_apply]
  exact sum_congr rfl fun i _ => f.part_comm x i

theorem boundary_map :
    IsLocalizedModule.map S f.sections f.sections P.boundary = Q.boundary := by
  apply IsLocalizedModule.linearMap_ext S f.sections f.sections
  rw [IsLocalizedModule.map_comp]
  exact LinearMap.ext f.boundary_comm

end Localizes

/-- A family of principal opens covering the base, each contained in
one member of the Čech covering. Bijectivity on every intersection
expresses that adding the chosen index does nothing on that open. -/
structure Refinement [LinearOrder I] where
  pivots : Set R
  span : Ideal.span pivots = ⊤
  chart : pivots → Nerve.{u,v,w'} R I
  restrict : ∀ a, Localizes P (chart a) (.powers a.val)
  index : pivots → I
  full : ∀ a, (chart a).Full (index a)

variable {P} [LinearOrder I] [Fintype I]

theorem Refinement.exact (F : Refinement.{u,v,w,w'} P) :
    Function.Exact P.boundary P.boundary := by
  let M := fun a => (F.chart a).Sections
  let f := fun a => (F.restrict a).sections
  haveI : ∀ a : F.pivots, IsLocalizedModule.Away a.val (f a) :=
    fun a => (F.restrict a).sections_localizes
  apply exact_of_isLocalized_span F.pivots F.span M f M f M f
  intro a
  dsimp only [f]
  rw [(F.restrict a).boundary_map]
  exact (F.chart a).full_exact (F.index a) (F.full a)

end
end Commuting.FibreModel.Nerve
