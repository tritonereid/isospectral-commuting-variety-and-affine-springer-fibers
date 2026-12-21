import Commuting.Torsor.Correct

/-! The dual system gives the infinitesimal lifting criterion for a
finite étale algebra. All rings are arbitrary commutative rings. -/
namespace Commuting.Torsor.Frame
open Module Algebra
noncomputable section
universe u
variable {R S C : Type u} {ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
    (P : Frame R S ι) [CommRing C] [Algebra R C] (I : Ideal C) (hI : I ^ 2 = ⊥)

include hI in
theorem near_one (x : C) (hx : Ideal.Quotient.mk I x = 1) : (2 - x) * x = 1 := by
  have h : Ideal.Quotient.mk I (x-1) = 0 := by rw [map_sub,hx,map_one,sub_self]
  linear_combination -nil I hI h h

include P hI in
theorem unique (f g : S →ₐ[R] C) (h : ∀ x, Ideal.Quotient.mk I (f x) = Ideal.Quotient.mk I (g x)) :
    f = g := by
  let d := ∑ i, f (P.u i) * g (P.v i)
  have hd : Ideal.Quotient.mk I d = 1 := by
    unfold d
    rw [map_sum]
    simp_rw [map_mul (Ideal.Quotient.mk I),h,← map_mul (Ideal.Quotient.mk I),← map_mul g]
    rw [← map_sum,← map_sum,P.unit,map_one,map_one]
  have hu := near_one I hI d hd
  apply AlgHom.ext
  intro x
  have he : d * f x = d * g x := by
    have hb := P.balanced f.toLinearMap g.toLinearMap x
    change (∑ i, f (P.u i * x) * g (P.v i)) = ∑ i, f (P.u i) * g (P.v i * x) at hb
    simp only [map_mul,mul_right_comm _ (f x),← mul_assoc,← Finset.sum_mul] at hb
    exact hb
  calc
    f x = (2-d) * (d * f x) := by rw [← mul_assoc,hu,one_mul]
    _ = g x := by rw [he,← mul_assoc,hu,one_mul]

include P hI in
theorem lift (f : S →ₐ[R] C ⧸ I) : ∃ g : S →ₐ[R] C, (Ideal.Quotient.mkₐ R I).comp g = f := by
  letI := P.projective
  obtain ⟨t,ht⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R I).toLinearMap
    f.toLinearMap (Ideal.Quotient.mkₐ_surjective R I)
  have h : ∀ x, Ideal.Quotient.mk I (t x) = f x := DFunLike.congr_fun ht
  let d := P.J t 1
  have hd : Ideal.Quotient.mk I d = 1 := (P.J_lifts t I f h 1).trans (map_one f)
  have hu := near_one I hI d hd
  let a : S →ₗ[R] C := (2-d) • P.J t
  have ha (x : S) : a x = (2-d) * P.J t x := rfl
  have h1 : a 1 = 1 := hu
  have hm (x y : S) : a (x*y) = a x * a y := by
    rw [ha,ha,ha,mul_mul_mul_comm,P.J_mul t I hI f h]
    change _ = _ * (d * _)
    rw [mul_assoc (2-d) (2-d),← mul_assoc (2-d) d,hu,one_mul]
  let g : S →ₐ[R] C := {
    __ := a
    map_zero' := map_zero a
    map_mul' := hm
    map_one' := h1
    commutes' r := by
      change a (algebraMap R S r) = _
      rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.algebraMap_eq_smul_one] }
  refine ⟨g,AlgHom.ext fun x => ?_⟩
  change Ideal.Quotient.mk I ((2-d) * P.J t x) = f x
  rw [map_mul,map_sub,hd,P.J_lifts t I f h,map_ofNat]
  ring

include P in
theorem formallyEtale : FormallyEtale R S where
  comp_bijective {_} _ _ I hI := ⟨fun f g h => P.unique I hI f g (DFunLike.congr_fun h),
    P.lift I hI⟩

include P in
theorem etale [IsNoetherianRing R] : Etale R S := by
  letI := P.finite
  exact ⟨P.formallyEtale,FinitePresentation.of_finiteType.mp inferInstance⟩
end
end Commuting.Torsor.Frame
