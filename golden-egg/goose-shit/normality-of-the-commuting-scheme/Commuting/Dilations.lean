import Commuting.Coordinates
import Commuting.Quotient
import Commuting.Grading
import Commuting.Trace

namespace Commuting
noncomputable section
open MvPolynomial DirectSum
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L)

theorem ideal_homogeneous : (bracketIdeal e).IsHomogeneous
    (homogeneousSubmodule (ι ⊕ ι) k) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨r,rfl⟩
  exact ⟨2,homogeneous e r⟩

abbrev totalPiece := quotientPiece (homogeneousSubmodule (ι ⊕ ι) k) (bracketIdeal e)
instance coordGrading : GradedRing (totalPiece e) := quotientGrading _ _ (ideal_homogeneous e)

theorem component_origin (p : Ambient ι k) :
    component (totalPiece e) 0 (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (bracketIdeal e) (C (constantCoeff p)) := by
  change Ideal.Quotient.mk (bracketIdeal e)
    ((decompose (homogeneousSubmodule (ι ⊕ ι) k) p 0 : Ambient ι k)) = _
  rw [show (decompose (homogeneousSubmodule (ι ⊕ ι) k) p 0 : Ambient ι k) =
    homogeneousComponent 0 p from decomposition.decompose'_apply _ _,
    homogeneousComponent_zero]
  rfl

def ray (a : L) : Ambient ι k →ₐ[k] Polynomial k :=
  aeval (Sum.elim (fun i => Polynomial.X * Polynomial.C (e.repr a i)) (fun _ => 0))

omit [Fintype ι] in
theorem ray_eval (a : L) (t : k) (p : Ambient ι k) :
    (ray e a p).eval t = pairEval e (t • a) 0 p := by
  have h : (Polynomial.aeval t).comp (ray e a) = pairEval e (t • a) 0 := by
    ext i
    cases i <;> simp [ray,pairEval]
    exact mul_comm _ _
  simpa using DFunLike.congr_fun h p

omit [Fintype ι] in
theorem origin_eval (p : Ambient ι k) : pairEval e 0 0 p = constantCoeff p := by
  have h : Sum.elim (fun i => e.repr 0 i) (fun i => e.repr 0 i) = (0 : ι ⊕ ι → k) := by
    ext i
    cases i <;> simp
  rw [pairEval,h,aeval_zero]
  rfl

theorem unit_component [Infinite k] (z : Coord e) (a : L) (c : k) (hc : c ≠ 0)
    (h : ∀ t : k, t ≠ 0 → point e (t • a) 0 (lie_zero _) z = c) :
    IsUnit (component (totalPiece e) 0 z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have he := line_at_origin (ray e a p) c (fun t ht => (ray_eval e a t p).trans (h t ht))
  rw [ray_eval, zero_smul, origin_eval] at he
  rw [component_origin, he]
  exact ((isUnit_iff_ne_zero.mpr hc).map C).map _

def biweight : ι ⊕ ι → ℕ × ℕ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))

theorem bihomogeneous (r : ι) : IsWeightedHomogeneous biweight (equation e r) (1,1) := by
  refine IsWeightedHomogeneous.sum _ _ _ ?_
  intro i _
  refine IsWeightedHomogeneous.sum _ _ _ ?_
  intro j _
  have h := (isWeightedHomogeneous_C (biweight (ι := ι)) (e.repr ⁅e i,e j⁆ r)).mul
    ((isWeightedHomogeneous_X k biweight (Sum.inl i)).mul
    (isWeightedHomogeneous_X k biweight (Sum.inr j)))
  simpa [biweight] using h

local instance : GradedRing (weightedHomogeneousSubmodule k (biweight (ι := ι))) :=
  weightedGradedAlgebra k _

theorem ideal_bihomogeneous : (bracketIdeal e).IsHomogeneous
    (weightedHomogeneousSubmodule k biweight) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨r,rfl⟩
  exact ⟨(1,1),bihomogeneous e r⟩

abbrev biPiece := quotientPiece (weightedHomogeneousSubmodule k biweight) (bracketIdeal e)
instance coordBigrading : GradedRing (biPiece e) := quotientGrading _ _ (ideal_bihomogeneous e)

end
end Commuting
