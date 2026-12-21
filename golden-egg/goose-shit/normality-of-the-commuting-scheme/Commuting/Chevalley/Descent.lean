import Commuting.Chevalley.Specialize
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Descent of integral functions along a dominant parametrization.
The generic fibre need not be finite. The test for constancy may be
restricted to the open set where a second integral function is nonzero. -/
namespace Commuting.Descent
open scoped TensorProduct
noncomputable section
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    [IsDomain R] (inj : Function.Injective (algebraMap R D))

include inj in
omit [IsDomain R] in
theorem generic [Algebra.FiniteType R D] (F : Type*) [Field F] [Algebra R F]
    [IsFractionRing R F] (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    [Algebra R K] [IsScalarTower R F K] : Nonempty (D →ₐ[R] K) := by
  letI := IsLocalization.flat F (nonZeroDivisors R)
  letI := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left R F D inj
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (F ⊗[R] D)
  obtain ⟨j,_⟩ := closedPoint F (F ⊗[R] D) K m
  exact ⟨(j.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

variable [IsDomain D] {K : Type*} [Field K] [Algebra R K]
    (j : D →ₐ[R] K) (faith : Function.Injective (algebraMap R K))

include faith in
theorem nonzero {d : D} (hd : IsIntegral R d) (hne : d ≠ 0) : j d ≠ 0 := by
  obtain ⟨r,hr,w,hw⟩ := hd.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  intro he
  apply hr
  apply faith
  rw [← j.commutes,hw,map_mul,he,zero_mul,map_zero]

include faith in
theorem integral_injective {x y : D} (hx : IsIntegral R x) (hy : IsIntegral R y)
    (he : j x = j y) : x = y := by
  by_contra h
  exact nonzero j faith (hx.sub hy) (sub_ne_zero.mpr h) (by rw [map_sub,he,sub_self])

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k D]
    [Algebra.FiniteType k D] [Algebra k R] [IsScalarTower k R D]
    [IsIntegrallyClosed R] {x d : D}

include inj in
theorem descend (hx : IsIntegral R x) (hd : IsIntegral R d) (hne : d ≠ 0)
    (h : ConstantOn k (algebraMap R D) d x) : ∃ p : R, algebraMap R D p = x := by
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  letI : Algebra.FiniteType R D := Algebra.FiniteType.of_restrictScalars_finiteType k R D
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  letI : IsGalois F Ω := ⟨⟩
  have hf : Function.Injective (algebraMap R Ω) :=
    (algebraMap F Ω).injective.comp (IsFractionRing.injective R F)
  obtain ⟨j⟩ := generic inj F Ω
  have e : j x ∈ (⊥ : IntermediateField F Ω) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    intro g _
    have base (r : R) : j (algebraMap R D r) = g (j (algebraMap R D r)) := by
      rw [j.commutes,IsScalarTower.algebraMap_apply R F Ω,g.commutes]
    exact (compare h j.toRingHom (g.toRingHom.comp j.toRingHom) base
      (nonzero j hf hd hne)).symm
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp e
  have hi : IsIntegral R y := (isIntegral_algebraMap_iff (algebraMap F Ω).injective).mp
    (by rw [hy]; exact hx.map j)
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨r,integral_injective j hf (isIntegral_algebraMap) hx ?_⟩
  rw [j.commutes,IsScalarTower.algebraMap_apply R F Ω,hr,hy]

end
end Commuting.Descent
