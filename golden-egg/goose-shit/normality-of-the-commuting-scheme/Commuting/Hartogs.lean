import Commuting.MaximalCM
import Commuting.Birational
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
Affine form of the extension step of Ginzburg 2.6.1. We work over the
reduced irreducible support. Instead of local cohomology, we use a
two-term regular sequence in the ideal of possible denominators.
-/
namespace Commuting.Ginzburg
open Depth Submodule
open scoped Pointwise
noncomputable section

/-- The local rings in codimension at most one are integrally closed.
For a domain this is the consequence of smoothness in codimension one
that is needed in the proof. -/
def NormalInCodimOne (R : Type*) [CommRing R] : Prop :=
  ∀ p : Ideal R, ∀ [_hp : p.IsPrime], p.height < 2 →
    IsIntegrallyClosed (Localization.AtPrime p)

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]

theorem local_denominator (good : NormalInCodimOne R)
    (x : FractionRing R) (hx : IsIntegral R x) (p : Ideal R) [p.IsPrime] (hp : p.height < 2) :
    ∃ a ∉ p, ∃ c : R, algebraMap R (FractionRing R) c = a • x := by
  let L := Localization.AtPrime p
  let K := FractionRing R
  letI : IsIntegrallyClosed L := good p hp
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral L x from hx.tower_top)
  obtain ⟨⟨c,s⟩,h⟩ := IsLocalization.surj p.primeCompl z
  refine ⟨s.val,s.property,c,?_⟩
  change z * algebraMap R L s.val = algebraMap R L c at h
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply R L K,
    IsScalarTower.algebraMap_apply R L K,← h,map_mul,hz,mul_comm]

variable [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S]
    (cm : MaximalCM R S) (bir : Birational (algebraMap R S))

include cm in
theorem faithful : Function.Injective (algebraMap R S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  exact one_ne_zero (torsion_free cm hn (show x • (1 : S) = 0 by
    rw [Algebra.smul_def,hx,zero_mul]))

include cm bir in
theorem generic_domain : IsDomain S := by
  haveI : NoZeroDivisors S := by
    constructor
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨a,c,ha,he⟩ := bir x
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx (torsion_free cm ha (by rw [Algebra.smul_def,he,map_zero]))
    right
    apply torsion_free cm hc
    rw [Algebra.smul_def,← he,mul_assoc,h,mul_zero]
  exact NoZeroDivisors.to_isDomain S

include cm in
/-- Hartogs extension for a rank-one algebra: membership at height-one
points forces membership globally. -/
theorem extension (j : S →ₐ[R] FractionRing R) (inj : Function.Injective j)
    (x : FractionRing R)
    (loc : ∀ p : Ideal R, p.IsPrime → p.height < 2 → ∃ a ∉ p, ∃ u, j u = a • x) :
    ∃ t, j t = x := by
  let I : Ideal R := (LinearMap.range j.toLinearMap).comap (LinearMap.toSpanSingleton R _ x)
  have high : AtLeast I S 2 := by
    apply depth_of_codimension cm
    intro p hp le
    by_contra! lo
    obtain ⟨a,ha,u,hu⟩ := loc p hp (by simpa using lo)
    exact ha (le (show a ∈ I from ⟨u,hu⟩))
  obtain ⟨a,ha,ra,h⟩ := (Depth.succ I S 1).mp high
  obtain ⟨b,hb,rb,_⟩ := (Depth.succ I _ 0).mp h
  obtain ⟨u,hu⟩ : ∃ u, j u = a • x := ha
  obtain ⟨v,hv⟩ : ∃ v, j v = b • x := hb
  have rel : a • v = b • u := inj (by rw [map_smul,map_smul,hv,hu,smul_comm])
  have mem : u ∈ a • (⊤ : Submodule R S) :=
    mem_of_isSMulRegular_quotient_of_smul_mem rb
      ((mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v,mem_top,rel⟩)
  obtain ⟨t,_,ht⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp mem
  have na : a ≠ 0 := by
    rintro rfl
    exact one_ne_zero (ra (show (0 : R) • (1 : S) = (0 : R) • (0 : S) by simp))
  have eq : a • j t = a • x := by rw [← map_smul,ht,hu]
  simp only [Algebra.smul_def] at eq
  exact ⟨t,mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr na) eq⟩

include cm bir in
/-- Ginzburg 2.6.1, affine algebra form over the reduced support.
A finite maximal CM algebra that is generically the structure algebra
over a domain regular in codimension one is its normalization. -/
theorem exists_normalization (good : NormalInCodimOne R) :
    Nonempty (S ≃ₐ[R] integralClosure R (FractionRing R)) := by
  letI := generic_domain cm bir
  obtain ⟨j,hj⟩ := embedding_of_birational (faithful cm) bir
  let f := j.codRestrict (integralClosure R (FractionRing R))
    (fun y => (Algebra.IsIntegral.isIntegral (R := R) y).map j)
  refine ⟨AlgEquiv.ofBijective f ⟨fun _ _ h => hj (congrArg Subtype.val h),?_⟩⟩
  intro x
  obtain ⟨t,ht⟩ := extension cm j hj x.val (by
    intro p hp hlt
    obtain ⟨a,ha,c,hc⟩ := local_denominator good _ x.property p hlt
    exact ⟨a,ha,algebraMap R S c,(j.commutes c).trans hc⟩)
  exact ⟨t,Subtype.ext ht⟩

include bir in
omit [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S] in
theorem generic_ext {T : Type*} [CommRing T] [Algebra R T] [IsDomain T]
    (inj : Function.Injective (algebraMap R T)) (f g : S →ₐ[R] T) : f = g := by
  ext s
  obtain ⟨a,c,ha,h⟩ := bir s
  apply mul_left_cancel₀ ((map_ne_zero_iff _ inj).mpr ha)
  rw [← f.commutes,← map_mul,h,f.commutes c,f.commutes a,← g.commutes a,← map_mul,h,g.commutes]

end
end Commuting.Ginzburg
