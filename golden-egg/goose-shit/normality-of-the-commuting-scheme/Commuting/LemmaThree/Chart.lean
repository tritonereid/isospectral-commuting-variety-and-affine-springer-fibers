import Commuting.LemmaThree.Formula
import Commuting.LemmaThree.Descent
import Commuting.Etale.Comparison

/-! Specializing the two denominators to the two coefficients of the
adjoint characteristic polynomials on the commuting scheme. -/
namespace Commuting.OrbitData
open Torsor Module Regular MvPolynomial
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] [FiniteDimensional k L] (e : Basis ι k L)
    (P : OrbitData k L G)

def δ (a : P.t) : k := aeval (e.equivFun (a:L)) (disc e)

theorem chartValue (b : Bool) (g : G) (u v : P.t) :
    (P.projection e (atChart e b)).val (g,u,v) = P.δ e (if b then v else u) := by
  change P.specializeParam e (g,u,v) (P.projection e (atChart e b)) = _
  rw [projected_disc,cartan_eval,param_coord]
  rfl

attribute [local instance] base Paper.viaPullback
variable [IsAlgClosed k] [Group G] [Group W] [Fintype W] (V : P.Reparam W)
    (U : P.RegularAction) (hu : U.ConstantUnits) [IsDomain (P.imageRing e)]
    (reg : ∃ a : P.t, LieAlgebra.IsRegular k (a:L))
    (D : ∀ b, Cover (localized (atChart e b) (P.weyl e V)))

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

include hu reg D in
theorem chartFormula (t : P.imageRing e →ₗ[Coord e] Coord e)
    (ht : ∀ b, PerfectAt (atChart e b) t) :
    ∃ c : kˣ, Formula (P.weyl e V) t (algebraMap k (Coord e) c.val) := by
  obtain ⟨a,ha⟩ := reg
  have h₀ : P.δ e a ≠ 0 := (is_regular e a).mpr ha
  obtain ⟨c,hc⟩ := P.formula e V U (P.δ e) a h₀ (P.chartValue e false) (P.chartValue e true)
    hu (D false) (D true) (ht false) (ht true)
  refine ⟨c,fun x => ?_⟩
  change P.projection e (t x) = P.projection e (Ideal.Quotient.mk _ (C c.val)) * _
  rw [P.projection_constant]
  exact hc x

include hu reg D in
theorem normFormula (t : P.normalized e →ₗ[Coord e] Coord e)
    (ht : ∀ b, PerfectAt (atChart e b) t)
    (E : ∀ b, Cover (localized (atChart e b) (Paper.weyl e P V))) :
    ∃ c : kˣ, Formula (Paper.weyl e P V) t (algebraMap k (Coord e) c.val) := by
  have hf (b : Bool) : Function.Bijective (overMap (atChart e b) (P.normalize e)) :=
    (D b).bijective (E b) _ (overMap_action _ _ (P.weyl_base e V))
  obtain ⟨c,hc⟩ := P.chartFormula e V U hu reg D (t.comp (P.normalize e).toLinearMap)
    (fun b => perfect_transfer _ _ _ (hf b) (ht b))
  obtain ⟨a,ha⟩ := reg
  have h₀ : P.δ e a ≠ 0 := (is_regular e a).mpr ha
  have hn := P.first_nonzero e _ a h₀ (P.chartValue e false)
  refine ⟨c,compare_formula _ ?_ (D false) (E false) (P.normalize e) (P.weyl_base e V) t hc⟩
  exact (map_ne_zero_iff _ (P.normalize_injective e)).mpr hn

end
end Commuting.OrbitData
