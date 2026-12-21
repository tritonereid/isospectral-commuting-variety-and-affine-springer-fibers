import Commuting.Chevalley.Affine
import Commuting.Chevalley.Charpoly
import Commuting.Chevalley.Descent

/-! Integrality of the Cartan coordinates from the characteristic
polynomial of the universal adjoint. -/
namespace Commuting.Flag.Adjoint.Affine
open Module MvPolynomial LieAlgebra LieModule
noncomputable section
variable {k L G ι κ : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine)
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]
    [Fintype ι] [Fintype κ] (e : Basis ι k L) (t : Basis κ k H)

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1200000

def extension := (U.base e t).toRingHom.toAlgebra

def tower : letI := U.extension e t
    IsScalarTower k (MvPolynomial ι k) (U.ParamRing κ) :=
  letI := U.extension e t
  IsScalarTower.of_algebraMap_eq (R := k) (S := MvPolynomial ι k) (A := U.ParamRing κ)
    (fun a => ((U.base e t).commutes a).symm)

abbrev Over (x : U.ParamRing κ) : Prop :=
  letI := U.extension e t
  IsIntegral (MvPolynomial ι k) x

theorem weight_integral (D : Diagonal H) (α : Weight k H L) :
    U.Over e t (U.cartan t (Weight.toLinear k H L α)) := by
  classical
  letI := U.extension e t
  let z := U.cartan t (Weight.toLinear k H L α)
  refine ⟨equation e,monic e,?_⟩
  apply U.param_ext t
  intro g a
  have he : (U.atParam t g a).toRingHom.comp (U.base e t).toRingHom =
      (aeval (⇑(e.repr (A.act g a)))).toRingHom := RingHom.ext (U.base_eval e t g a)
  have hz : (U.atParam t g a).toRingHom z = α a := U.cartan_eval t g a _
  rw [map_zero]
  change (U.atParam t g a).toRingHom ((equation e).eval₂ (U.base e t).toRingHom z) = 0
  rw [Polynomial.hom_eval₂,he,hz,← Polynomial.eval_map]
  exact root_equation e D (A.act g) a α

theorem of_span (D : Diagonal H) (l : Dual k H)
    (hl : l ∈ Submodule.span k (Set.range (Weight.toLinear k H L))) :
    U.Over e t (U.cartan t l) := by
  letI := U.extension e t
  letI := U.tower e t
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨α,rfl⟩ := hl
    exact U.weight_integral e t D α
  | zero =>
    rw [show U.cartan t 0 = 0 by apply U.param_ext t; intros; rw [cartan_eval,map_zero]; rfl]
    exact isIntegral_zero
  | add l m _ _ hl hm =>
    have h : U.cartan t (l + m) = U.cartan t l + U.cartan t m := by
      apply U.param_ext t
      intros
      rw [map_add,cartan_eval,cartan_eval,cartan_eval,LinearMap.add_apply]
    rw [h]
    exact IsIntegral.add (R := MvPolynomial ι k) (A := U.ParamRing κ) (x := U.cartan t l) (y := U.cartan t m) hl hm
  | smul r l _ hl =>
    have h : U.cartan t (r • l) = r • U.cartan t l := by
      apply U.param_ext t
      intros
      rw [map_smul,cartan_eval,cartan_eval,LinearMap.smul_apply]
    rw [h]
    exact IsIntegral.smul (B := U.ParamRing κ) (S := MvPolynomial ι k) (x := U.cartan t l) r hl

variable [IsTriangularizable k H L] [IsKilling k L]

theorem linear_integral (l : Dual k H) : U.Over e t (U.cartan t l) :=
  U.of_span e t (killing_diagonal H) l (by rw [IsKilling.span_weight_eq_top]; trivial)

end
end Commuting.Flag.Adjoint.Affine
