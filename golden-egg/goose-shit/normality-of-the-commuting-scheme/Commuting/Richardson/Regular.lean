import Commuting.Richardson.Lift
import Commuting.Chevalley.Regular

/-! A commuting pair whose first entry is generic lies in the closure of
simultaneous translates of the Cartan. This argument needs the affine
coordinate algebra of the action, but no hypothesis on nilpotent orbits. -/
namespace Commuting.Richardson
open Module MvPolynomial LieAlgebra Flag
noncomputable section
variable {k L ι κ G K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [Fintype ι] [Fintype κ] (e : Basis ι k L)
    [Group G] {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (t : Basis κ k H)
    {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates) (D : Diagonal H)
    (p : Ambient ι k) (hp : ∀ (g : G) (a b : H), pairEval e (A.act g a) (A.act g b) p = 0)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

include hp D in
theorem closed_test (u : U.ParamRing κ →ₐ[k] k) (v : Ambient ι k →ₐ[k] k)
    (eq : ∀ i, u (U.base e t (X i)) = v (X (.inl i)))
    (hz : ∀ i, v (equation e i) = 0) (hn : u (U.disc t) ≠ 0) : v p = 0 := by
  obtain ⟨g,a,rfl⟩ := U.all_points t u
  obtain ⟨y,hy⟩ := e.equivFun.surjective (fun i => v (X (.inr i)))
  have hv : v = pairEval e (A.act g a) y := by
    apply algHom_ext
    rintro (i|i) <;> rw [pairEval,aeval_X]
    · rw [← eq,U.base_eval,aeval_X]; rfl
    · exact (congrFun hy i).symm
  rw [hv] at hz ⊢
  have hc : ⁅A.act g a,y⁆ = 0 := by
    apply e.equivFun.injective
    rw [map_zero]
    exact funext fun i => (equation_eval e _ _ i).symm.trans (hz i)
  obtain ⟨b,rfl⟩ := (moved_centralizer D (A.act g) a ((U.disc_regular t g a).mp hn) y).mp hc
  exact hp g a b

include hp D U E t in
theorem regular_test [Field K] [IsAlgClosed K] [Algebra k K] (x y : ι → K)
    (inj : Function.Injective (aeval x : MvPolynomial ι k →ₐ[k] K))
    (hz : ∀ i, aeval (Sum.elim x y) (equation e i) = 0) :
    aeval (Sum.elim x y) p = 0 := by
  letI := U.extension e t
  letI := U.tower e t
  letI : IsDomain (U.ParamRing κ) := NoZeroDivisors.to_isDomain (MvPolynomial κ U.O)
  have hu : Function.Injective (algebraMap (MvPolynomial ι k) (U.ParamRing κ)) := U.dominant e t D E
  obtain ⟨j,hj,hn⟩ := Descent.lift_injective hu (aeval x) inj (U.disc_integral D e t) (U.disc_ne t)
  exact Descent.transfer j (aeval (Sum.elim x y)) (fun i => U.base e t (X i))
    (fun i => X (.inl i)) (equation e) (U.disc t) p
    (fun i => (hj (X i)).trans (by rw [aeval_X,aeval_X]; rfl)) hz hn
    (closed_test e t U D p hp)
end
end Commuting.Richardson
