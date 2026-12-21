import Commuting.WeightV2.Base
import Commuting.Paper

/-! Every function on the normalization of the isospectral image
is a finite sum of homogeneous functions of nonnegative bidegrees.
No reducedness or normality of the commuting scheme is assumed. -/
namespace Commuting.OrbitData
open WeightV2
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G) [IsDomain (P.imageRing e)]

attribute [local instance] Paper.viaPullback
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000

abbrev normDil := WeightV2.normal (P.torus e) (P.torus_scalar e)

theorem normalized_character (x : P.normalized e) (i : ℕ × ℕ) :
    x ∈ W (P.normDil e) i ↔ hasWeight e (P.normalizedScale e) i x := by
  rw [mem_W]
  have hs (a : k) :
      algebraMap (Coord e) (P.normalized e) (algebraMap k (Coord e) a) =
      algebraMap k (P.normalized e) a := by
    rw [IsScalarTower.algebraMap_apply k (P.imageRing e) (P.normalized e)]
    exact congrArg (algebraMap (P.imageRing e) (P.normalized e)) (P.projection_constant e a)
  constructor
  · intro h u v
    rw [hs,← Algebra.smul_def]
    exact h (u,v)
  · rintro h ⟨u,v⟩
    rw [Algebra.smul_def,← hs]
    exact h u v

variable [CharZero k]

theorem normalized_span :
    Submodule.span k {x : P.normalized e | ∃ i : ℕ × ℕ, hasWeight e (P.normalizedScale e) i x}
      = ⊤ := by
  letI := P.finiteType_four e
  simpa only [← P.normalized_character e] using
    WeightV2.normalized (P.torus e) (P.torus_scalar e) (P.image_parts e)

end
end Commuting.OrbitData
