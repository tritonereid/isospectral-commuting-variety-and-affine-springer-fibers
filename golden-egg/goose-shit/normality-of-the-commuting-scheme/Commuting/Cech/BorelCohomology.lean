import Commuting.Cech.Borel
import Mathlib.Tactic.LinearCombination

namespace Commuting.Cech.Cover
open CategoryTheory
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T] (P : Cover k A T) (b : T)

/-- Čech cup product on Kᵇ in degree zero. The order of factors on
the overlap is the Alexander–Whitney order. -/
def cup (x y : LinearMap.ker P.endMap) : LinearMap.ker P.endMap := by
  obtain ⟨⟨⟨⟨a,a'⟩,u⟩,z⟩,hx⟩ := x
  obtain ⟨⟨⟨⟨d,d'⟩,v⟩,w⟩,hy⟩ := y
  refine ⟨(((a*d,a'*d'),P.u a*v+u*P.v d'),P.u a*w+z*P.v d'),?_⟩
  change P.u a - P.v a' - P.u P.d*u = 0 at hx
  change P.u d - P.v d' - P.u P.d*v = 0 at hy
  change P.u (a*d) - P.v (a'*d') - P.u P.d*(P.u a*v+u*P.v d') = 0
  rw [map_mul,map_mul]
  linear_combination (P.v d')*hx + (P.u a)*hy

def sections : LinearMap.ker P.endMap →ₗ[k] P.cycles :=
  P.forget.comp P.restrictZero

theorem sections_surjective : Function.Surjective P.sections :=
  P.forget_surjective.comp P.restrict_surjective

theorem cup_sections (x y : LinearMap.ker P.endMap) :
    P.sections (P.cup x y) = P.sections x * P.sections y := by
  rcases x with ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
  rcases y with ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
  rfl

variable [IsDomain T]

def RepresentsBoundary (a : P.cycles) : Prop :=
  ∀ z : LinearMap.ker P.endMap, P.sections z = a → z ∈ LinearMap.range (P.coreCycles b)

theorem represents_iff (a : P.cycles) : P.RepresentsBoundary b a ↔ a ∈ P.boundaries := by
  have hb (z : LinearMap.ker P.endMap) :
      z ∈ LinearMap.range (P.coreCycles b) ↔ P.sections z ∈ P.boundaries := by
    rw [P.core_range]
    change Ideal.Quotient.mk P.boundaries (P.sections z) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := P.sections_surjective a
    exact (hb z).mp (h z rfl)
  · intro h z he
    exact (hb z).mpr (he.symm ▸ h)

def borelBoundaries : Ideal P.cycles where
  carrier := {a | P.RepresentsBoundary b a}
  zero_mem' := (P.represents_iff b _).mpr (P.boundaries.zero_mem)
  add_mem' {a c} ha hc := (P.represents_iff b _).mpr (P.boundaries.add_mem
    ((P.represents_iff b a).mp ha) ((P.represents_iff b c).mp hc))
  smul_mem' r a h := (P.represents_iff b _).mpr
    (P.boundaries.smul_mem r ((P.represents_iff b a).mp h))

abbrev BorelHZero := ↥P.cycles ⧸ P.borelBoundaries b

/-- Restriction onto the nilpotent-line complex is an algebra isomorphism. -/
def borelRestriction : P.BorelHZero b ≃ₐ[k] P.HZero :=
  Ideal.quotientEquivAlgOfEq k (Ideal.ext (P.represents_iff b))

def borelClass : LinearMap.ker P.endMap →ₗ[k] P.BorelHZero b :=
  (Ideal.Quotient.mkₐ k _).toLinearMap.comp P.sections

theorem cup_class (x y : LinearMap.ker P.endMap) :
    P.borelClass b (P.cup x y) = P.borelClass b x * P.borelClass b y :=
  (congrArg (Ideal.Quotient.mk _) (P.cup_sections x y)).trans (map_mul _ _ _)

theorem borelClass_zero (z : LinearMap.ker P.endMap) :
    P.borelClass b z = 0 ↔ z ∈ LinearMap.range (P.coreCycles b) := by
  rw [P.core_range]
  exact (P.borelRestriction b).map_eq_zero_iff.symm

theorem restrict_class (z : LinearMap.ker P.endMap) :
    P.borelRestriction b (P.borelClass b z) = P.cohomologyMap (P.restrictZero z) := rfl

def borelAlgebra : (P.borel b).complex.homology 0 ≅ ModuleCat.of k (P.BorelHZero b) :=
  P.borelZero b ≪≫ (P.borelRestriction b).symm.toLinearEquiv.toModuleIso

end
end Commuting.Cech.Cover
