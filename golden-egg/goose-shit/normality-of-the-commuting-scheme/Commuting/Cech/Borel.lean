import Commuting.Cech.Four
import Commuting.Cech.Homology

/-! Two-chart totalization for a two-generator Koszul algebra.
In the local frames φ,θ, the differential is dφ = d and dθ = 0.
On the overlap φ₂ = c φ₁ + b θ and θ₂ = θ₁. The parameter b is
arbitrary. Taking b = 0 would presuppose a global splitting. -/
namespace Commuting.Cech.Cover
open CategoryTheory
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T] (P : Cover k A T) (b : T)

abbrev Minus (A T : Type u) := (A × A) × ((A × A) × T)
abbrev Middle (A T : Type u) := ((A × A) × T) × T

/-- The top Koszul generator is ordered φ∧θ. -/
def topMap : A × A →ₗ[k] Minus A T :=
  (0 : A × A →ₗ[k] A × A).prod P.first

/-- The off-diagonal term records the change of the lift of φ.
An element has components (φ,θ,Čech φ∧θ). -/
def coreMap : Minus A T →ₗ[k] Middle A T where
  toFun z := (P.first z.1,P.last z.2 - b * P.v z.1.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add,Prod.mk_add_mk]
    congr 1
    abel
  map_smul' s x := by simp [smul_sub]

def endMap : Middle A T →ₗ[k] T := P.last.comp (LinearMap.fst _ _ _)

theorem square_top : (P.coreMap b).comp P.topMap = 0 := by
  apply LinearMap.ext
  intro z
  refine Prod.ext (map_zero P.first) ?_
  change P.last (P.first z) - b * P.v 0 = 0
  rw [map_zero,mul_zero,sub_zero]
  exact DFunLike.congr_fun P.square z

theorem square_core : P.endMap.comp (P.coreMap b) = 0 := by
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun P.square z.1

def borel : Four k where
  a := ModuleCat.of k (A × A)
  b := ModuleCat.of k (Minus A T)
  c := ModuleCat.of k (Middle A T)
  d := ModuleCat.of k T
  f := ModuleCat.ofHom P.topMap
  g := ModuleCat.ofHom (P.coreMap b)
  h := ModuleCat.ofHom P.endMap
  fg := ModuleCat.hom_ext (P.square_top b)
  gh := ModuleCat.hom_ext (P.square_core b)

theorem borel_vanish [IsDomain A] (i : ℤ) (hn : i ≠ -1) (hi : i ≠ 0) :
    Limits.IsZero ((P.borel b).complex.homology i) := by
  apply Four.vanish _ _ _ i hn hi
  · intro x y h
    exact P.negative (congrArg (fun z : Minus A T => z.2) h)
  · intro z
    obtain ⟨a,ha⟩ := P.positive z
    exact ⟨(a,0),ha⟩

/-- The projection to Kₙ on cocycles in degree zero. -/
def restrictZero : LinearMap.ker P.endMap →ₗ[k] LinearMap.ker P.last where
  toFun z := ⟨z.val.1,z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_surjective : Function.Surjective P.restrictZero :=
  fun z => ⟨⟨(z.val,0),z.property⟩,rfl⟩

def coreCycles : Minus A T →ₗ[k] LinearMap.ker P.endMap :=
  (P.borel b).last.moduleCatToCycles

theorem restrict_core (z : Minus A T) :
    P.restrictZero (P.coreCycles b z) = P.toCycles z.1 := rfl

/-- The correction of the θ-component is possible because the last
map of the nilpotent-line complex is onto. -/
theorem lift_boundary (z : LinearMap.ker P.endMap) (p : A × A)
    (h : P.toCycles p = P.restrictZero z) :
    ∃ y, P.coreCycles b y = z := by
  obtain ⟨q,hq⟩ := P.positive (z.val.2 + b * P.v p.2)
  refine ⟨(p,q),Subtype.ext (Prod.ext (congrArg Subtype.val h) ?_)⟩
  exact sub_eq_of_eq_add hq

variable [IsDomain T]

theorem core_range :
    LinearMap.range (P.coreCycles b) = LinearMap.ker (P.cohomologyMap.comp P.restrictZero) := by
  ext z
  change (∃ y, P.coreCycles b y = z) ↔ P.restrictZero z ∈ LinearMap.ker P.cohomologyMap
  rw [← P.maps_boundaries]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1,rfl⟩
  · rintro ⟨p,hp⟩
    exact P.lift_boundary b z p hp

def borelZeroEquiv :
    (LinearMap.ker P.endMap ⧸ LinearMap.range (P.coreCycles b)) ≃ₗ[k] P.HZero :=
  (Submodule.quotEquivOfEq _ _ (P.core_range b)).trans
    ((P.cohomologyMap.comp P.restrictZero).quotKerEquivOfSurjective
      (((Ideal.Quotient.mkₐ_surjective k P.boundaries).comp P.forget_surjective).comp
        P.restrict_surjective))

def borelZero : (P.borel b).complex.homology 0 ≅ ModuleCat.of k P.HZero :=
  (P.borel b).zeroIso ≪≫ (P.borel b).last.moduleCatHomologyIso ≪≫
    (P.borelZeroEquiv b).toModuleIso

end
end Commuting.Cech.Cover
