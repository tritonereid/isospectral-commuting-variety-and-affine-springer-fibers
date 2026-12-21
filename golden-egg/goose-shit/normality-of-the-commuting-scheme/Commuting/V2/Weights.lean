import Commuting.WeightV2.Theorem

/-! The nonnegative characters on the normalization form an internal bigrading. -/
namespace Commuting.V2
open DirectSum WeightV2
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G) [IsDomain (P.imageRing e)]
attribute [local instance] Paper.viaPullback
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

abbrev pieces (i : Index) : AddSubgroup (P.normalized e) :=
  (W (P.normDil e) i).toAddSubgroup

theorem mem_pieces (i : Index) (x : P.normalized e) :
    x ∈ pieces e P i ↔ hasWeight e (P.normalizedScale e) i x := P.normalized_character e x i

theorem graded (i : Index) (x : Coord e) (hx : x ∈ biPiece e i) :
    algebraMap (Coord e) (P.normalized e) x ∈ pieces e P i := by
  rw [mem_pieces]
  intro u v
  exact (P.pullback_dilation e u v x).trans ((congrArg (P.pullback e)
    ((dilation_bi e u v hx).trans (Algebra.smul_def _ _))).trans (map_mul _ _ _))

private theorem independent {k E : Type*} [Field k] [CharZero k] [AddCommGroup E]
    [Module k E] (T : Tor k → E →ₗ[k] E) :
    Function.Injective (DirectSum.coeAddMonoidHom (eig T)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [coeAddMonoidHom_eq_dfinsuppSum] at hx
  apply DFinsupp.ext
  intro i
  by_cases hi : i ∈ x.support
  · apply Subtype.ext
    apply separate_part T ⊥ (by simp) i (x.support.erase i) (Finset.notMem_erase _ _)
      (x i) (x i).property (fun j => x j) (fun j => (x j).property)
    rw [Finset.add_sum_erase _ (fun j => (x j : E)) hi]
    exact hx
  exact DFinsupp.notMem_support_iff.mp hi

variable [CharZero k]

theorem internal : DirectSum.IsInternal (W (P.normDil e)) := by
  refine ⟨independent _,(LinearMap.range_eq_top (f := coeLinearMap (W (P.normDil e)))).mp ?_⟩
  rw [range_coeLinearMap,eq_top_iff,← P.normalized_span e,Submodule.span_le]
  rintro x ⟨i,hi⟩
  exact (le_iSup (W (P.normDil e)) i) ((P.normalized_character e x i).mpr hi)

instance grading : GradedRing (pieces e P) where
  one_mem := weight_one (P.normDil e)
  mul_mem := by intro i j x y hx hy; exact weight_mul (P.normDil e) hx hy
  toDecomposition := (show DirectSum.IsInternal (pieces e P) from internal e P).chooseDecomposition

end
end Commuting.V2
