import Commuting.Normal
import Commuting.CohenMacaulay
import Mathlib.FieldTheory.Galois.Basic

namespace Commuting.Ginzburg
noncomputable section
variable {N B W : Type*} [CommRing N] [CommRing B] [Algebra N B]
    [Group W] (σ : W →* (B ≃ₐ[N] B))

section Generic
variable {F E : Type*} [Field F] [Field E]
    [Algebra N F] [IsFractionRing N F] [Algebra N E] [Algebra F E]
    [IsScalarTower N F E] [FiniteDimensional F E] [IsGalois F E]
    (j : B →ₐ[N] E) (hj : Function.Injective j)
    (covers : ∀ g : E ≃ₐ[F] E, ∃ w, ∀ b, g (j b) = j (σ w b))

omit [Algebra N F] [IsFractionRing N F] [IsScalarTower N F E] in
include covers in
theorem generic_fixed (b : invariants σ) : ∃ x : F, algebraMap F E x = j b := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (j b)).mpr
  intro g
  obtain ⟨w, hw⟩ := covers g
  rw [hw,b.property w]

include covers hj in
/-- Gi 1.5.1(i), first isomorphism, affine form. N is the normalization
of the reduced commuting ring, B the integral algebra upstairs. -/
def gi151 [IsDomain N] [IsIntegrallyClosed N] [Algebra.IsIntegral N B] :
    N ≃ₐ[N] invariants σ :=
  AlgEquiv.ofBijective (Algebra.ofId N (invariants σ)) (by
    constructor
    · intro a b h
      apply IsFractionRing.injective N F
      apply (algebraMap F E).injective
      rw [← IsScalarTower.algebraMap_apply N F E, ← IsScalarTower.algebraMap_apply N F E,
        ← j.commutes, ← j.commutes]
      exact congrArg (fun x : invariants σ => j x) h
    · intro b
      obtain ⟨x, hx⟩ := generic_fixed σ j covers b
      let f := IsScalarTower.toAlgHom N F E
      have hi : IsIntegral N (f x) := by
        change IsIntegral N (algebraMap F E x)
        rw [hx]
        exact (Algebra.IsIntegral.isIntegral (R := N) (b : B)).map j
      obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
        ((isIntegral_algHom_iff f f.injective).mp hi)
      refine ⟨n, Subtype.ext (hj ?_)⟩
      change j (algebraMap N B n) = j b
      rw [j.commutes, IsScalarTower.algebraMap_apply N F E, hn, hx])

end Generic

section Average
variable [Fintype W]

def sumMap : B →ₗ[N] invariants σ where
  toFun b := ⟨∑ w, σ w b, by
    intro g
    rw [map_sum]
    simpa only [map_mul, AlgEquiv.mul_apply] using
      (Group.mulLeft_bijective g).sum_comp (fun w => σ w b)⟩
  map_add' x y := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' r x := Subtype.ext (by simp [Finset.smul_sum])

theorem reynolds (e : N ≃ₐ[N] invariants σ)
    (hu : IsUnit (Fintype.card W : N)) :
    ∃ p : B →ₗ[N] N, Function.LeftInverse p (algebraMap N B) := by
  obtain ⟨u,hu⟩ := hu
  let q := e.symm.toLinearMap.comp (sumMap σ)
  have one : q 1 = (u : N) := by
    have hs : sumMap σ 1 = e (Fintype.card W : N) := by
      apply Subtype.ext
      change (∑ w, σ w (1 : B)) = _
      simp
    change e.symm (sumMap σ 1) = _
    rw [hs, e.symm_apply_apply,hu]
  refine ⟨(↑(u⁻¹) : N) • q, fun a => ?_⟩
  change ↑(u⁻¹) * q (algebraMap N B a) = a
  rw [show algebraMap N B a = a • (1 : B) by simp [Algebra.smul_def],
      map_smul, smul_eq_mul, one, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul]

/-- Gi 1.3.5, §6.4 after the finite direct image step. -/
theorem gi135 [IsNoetherianRing N] (e : N ≃ₐ[N] invariants σ)
    (hu : IsUnit (Fintype.card W : N)) (pushforward : FullDepth N B) :
    CohenMacaulay N := by
  obtain ⟨p,hp⟩ := reynolds σ e hu
  exact cm_of_retraction p hp pushforward
end Average
end
end Commuting.Ginzburg
