import Commuting.GlobalDual.BaseValue
import Commuting.GlobalDual.Borel

/-! An ordinary evaluation on forms in a marked chart has both
eigenvalue properties after forgetting the markings. -/
namespace Commuting.GlobalDual
open CategoryTheory Module FibreModel
noncomputable section
universe u
variable {k L ι R V : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    {e : Basis ι k L} [CommRing R] {θ : Ambient ι k →+* R}
    {B : Koszul.Complex R} (ρ : Kg e ⟶ via θ B)
    [AddCommGroup V] [Module k V] (φ : R →+* k) (j : V →ₗ[k] L) (r : ℕ)

structure MarkedEvaluation where
  out : low B r →ₛₗ[φ] ↥(⋀[k]^r (Dual k V))
  kills : ∀ w, out (δ B r w) = 0
  natural : ∀ α : Fin r → Dual k L, out ((asRestriction ρ).f r (ordered e α)) =
    exteriorPower.ιMulti k r (fun i => (α i).comp j)

namespace MarkedEvaluation
variable {ρ φ j r} (q : MarkedEvaluation ρ φ j r)
    {ψ : Ambient ι k →+* k} (h : ∀ a, φ (θ a) = ψ a)

def forget : Evaluation (asRestriction ρ) ψ j r where
  out := {
    toFun := fun x => q.out x
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := by
      intro a x
      change q.out (θ a • (show low B r from x)) = ψ a • q.out _
      rw [q.out.map_smulₛₗ,h] }
  kills := q.kills
  natural := q.natural

theorem scalar (z : R) : (q.forget h).Eigen (weight θ B z) (φ z) :=
  fun x _ => q.out.map_smulₛₗ z x

end MarkedEvaluation

variable {G : Type u} (O : OrbitData k L G) (π : R →+* O.imageRing e)
attribute [local instance] Paper.ambientImage

theorem marked_point (hp : ∀ a, algebraMap (Ambient ι k) (O.imageRing e) a = π (θ a))
    (p : O.Param) (a : Ambient ι k) :
    ((O.atParam e p).comp π) (θ a) = (pairEval e (O.first p) (O.second p)).toRingHom a := by
  rw [RingHom.comp_apply,← hp]
  rfl

end
end Commuting.GlobalDual
