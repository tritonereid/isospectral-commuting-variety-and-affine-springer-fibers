import Commuting.Smooth.Engel
import Commuting.Richardson.Regular

/-! The two orbit maps for two Cartans are dominant. Their regular
images have a common point, giving conjugacy. -/
namespace Commuting.Regular
open Module MvPolynomial LieAlgebra Flag
noncomputable section
variable {k L G ι κ K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H J : LieSubalgebra k L) [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]
    [Fintype ι] (e : Basis ι k L) [Fintype κ] (t : Basis κ k H)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

include E in
theorem lift [Field K] [IsAlgClosed K] [Algebra k K] (i : MvPolynomial ι k →ₐ[k] K)
    (hi : Function.Injective i) :
    ∃ j : U.ParamRing κ →ₐ[k] K, (∀ p, j (U.base e t p) = i p) ∧ j (U.disc t) ≠ 0 := by
  letI := U.extension e t
  letI := U.tower e t
  letI : IsDomain (U.ParamRing κ) := NoZeroDivisors.to_isDomain (MvPolynomial κ U.O)
  have hu : Function.Injective (algebraMap (MvPolynomial ι k) (U.ParamRing κ)) :=
    U.dominant e t (Reductive.diagonal H) E
  exact Descent.lift_injective hu i hi (U.disc_integral (Reductive.diagonal H) e t) (U.disc_ne t)

include U E in
theorem intersection :
    ∃ (g f : G) (a : H) (b : J), Flag.Regular H a ∧ Flag.Regular J b ∧ A.act g a = A.act f b := by
  let e := finBasis k L
  let t := finBasis k H
  let s := finBasis k J
  let R := MvPolynomial (Fin (finrank k L)) k
  let F := FractionRing R
  let K := AlgebraicClosure F
  let i := IsScalarTower.toAlgHom k R K
  have hi : Function.Injective i := (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  obtain ⟨u,hu,hnu⟩ := lift U E H e t i hi
  obtain ⟨v,hv,hnv⟩ := lift U E J e s i hi
  by_contra hn
  refine hnv (Descent.transfer u v (U.base e t) (U.base e s) (fun _ : Empty => 0)
    (U.disc t) (U.disc s) (fun p => (hu p).trans (hv p).symm) (fun a => a.elim) hnu ?_)
  intro u v he _ hu'
  obtain ⟨g,a,rfl⟩ := U.all_points t u
  obtain ⟨f,b,rfl⟩ := U.all_points s v
  by_contra hv'
  refine hn ⟨g,f,a,b,(U.disc_regular t g a).mp hu',(U.disc_regular s f b).mp hv',?_⟩
  apply e.equivFun.injective
  ext j
  have h := he (X j)
  rw [U.base_eval,U.base_eval,aeval_X,aeval_X] at h
  exact h

include U E in
theorem conjugate : ∃ g : G, ∀ x : L, x ∈ H ↔ A.act g x ∈ J := by
  obtain ⟨g,f,a,b,ha,hb,he⟩ := intersection U E H J
  refine ⟨f⁻¹*g,fun x => ?_⟩
  rw [← Flag.centralizer (Reductive.diagonal H) a ha,← Flag.centralizer (Reductive.diagonal J) b hb,
    ← equiv_zero_iff (A.act g),← equiv_zero_iff (A.act f) (x := ⁅(b:L),A.act (f⁻¹*g) x⁆),
    LieEquiv.map_lie,LieEquiv.map_lie,he,A.mul,A.inv']
end
end Commuting.Regular
