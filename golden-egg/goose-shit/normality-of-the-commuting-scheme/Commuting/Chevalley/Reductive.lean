import Commuting.Chevalley.Center
import Commuting.Chevalley.Restriction

/-! Chevalley restriction with a centre. Invariant linear forms give polynomials
of degree one on the ambient Lie algebra, hence integral elements. -/
namespace Commuting.Flag.Adjoint
open Module MvPolynomial LieAlgebra LieModule
noncomputable section
variable {k L G ι κ : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Group G] {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]
    {A : Adjoint k L G} (U : A.Affine)
    [Fintype ι] [Fintype κ] (e : Basis ι k L) (t : Basis κ k H)
    (D : Diagonal H) (S : A.SeparatesCenter)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace Affine
omit [FiniteDimensional k L] [H.IsCartanSubalgebra] in
theorem fixed_integral (l : Dual k L) (h : l ∈ A.fixedLinear) :
    U.Over e t (U.cartan t (H.toSubmodule.subtype.dualMap l)) := by
  letI := U.extension e t
  let p : MvPolynomial ι k := ∑ i, C (l (e i)) * X i
  have he : U.cartan t (H.toSubmodule.subtype.dualMap l) = U.base e t p := by
    apply U.param_ext t
    intro g a
    rw [U.cartan_eval,U.base_eval]
    change l a = _
    conv_lhs => rw [← h g a,← e.sum_repr (A.act g a),map_sum]
    simp only [p,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact isIntegral_algebraMap (R := MvPolynomial ι k) (A := U.ParamRing κ) (x := p)

include D S in
theorem all_integral [IsTriangularizable k H L] (l : Dual k H) :
    U.Over e t (U.cartan t l) := by
  letI := U.extension e t
  obtain ⟨f,hf,c,hc,rfl⟩ := Submodule.mem_sup.mp ((weight_span H D S).symm ▸
    (show l ∈ (⊤ : Submodule k (Dual k H)) from trivial) :
    l ∈ Submodule.span k (Set.range (Weight.toLinear k H L)) ⊔
      A.fixedLinear.map H.toSubmodule.subtype.dualMap)
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hc
  have he : ∀ c, U.cartan t (f+c) = U.cartan t f + U.cartan t c := by
    intro c
    apply U.param_ext t
    intros
    rw [map_add,cartan_eval,cartan_eval,cartan_eval,LinearMap.add_apply]
  rw [he]
  exact IsIntegral.add (R := MvPolynomial ι k) (A := U.ParamRing κ) (x := U.cartan t f)
    (y := U.cartan t (H.toSubmodule.subtype.dualMap z))
    (U.of_span e t D f hf) (U.fixed_integral e t z hz)

include U S in
theorem reductive [IsAlgClosed k] (E : A.Integrates) :
    (A.orbit D).Chevalley e (A.representatives H D).reparam := by
  let t := finBasis k H
  exact U.restriction e t _ (U.all_integral e t D S) E

end Affine
omit [CharZero k] in
theorem separates_trivial (A : Adjoint k L G) [IsKilling k L] :
    A.SeparatesCenter := by
  intro x hx _
  rw [center_eq_bot] at hx
  exact hx
end
end Commuting.Flag.Adjoint
