import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Linear algebra for the converse trace criterion. Replace each generalized
eigenvalue by its image under an arbitrary additive functional and discard
the nilpotent part. -/
namespace Commuting.Cartan
open Module DirectSum LinearMap
open scoped Classical
noncomputable section
variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (φ : k →+ k)

theorem internal : IsInternal f.maxGenEigenspace :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top

omit [IsAlgClosed k] in
theorem finite : {a | f.maxGenEigenspace a ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace

theorem exists_twist : ∃ g : Module.End k V,
    ∀ a, ∀ x ∈ f.maxGenEigenspace a, g x = φ a • x := by
  classical
  letI := (internal f).chooseDecomposition
  let h (a : k) : f.maxGenEigenspace a →ₗ[k] V := φ a • (f.maxGenEigenspace a).subtype
  refine ⟨(toModule k k V h).comp (decomposeLinearEquiv f.maxGenEigenspace).toLinearMap,
    fun a x hx => ?_⟩
  rw [comp_apply,LinearEquiv.coe_coe,decomposeLinearEquiv_apply,decompose_of_mem _ hx]
  exact toModule_lof k (φ := h) a ⟨x,hx⟩

def twist := (exists_twist f φ).choose

theorem on_space {a : k} {x : V} (hx : x ∈ f.maxGenEigenspace a) :
    twist f φ x = φ a • x := (exists_twist f φ).choose_spec a x hx

theorem preserves (a : k) :
    Set.MapsTo (twist f φ ∘ₗ f) (f.maxGenEigenspace a) (f.maxGenEigenspace a) := by
  intro x hx
  have h := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) a hx
  rw [comp_apply,on_space f φ h]
  exact (f.maxGenEigenspace a).smul_mem _ h

theorem trace_block (a : k) :
    trace k _ ((twist f φ ∘ₗ f).restrict (preserves f φ a)) =
      φ a * (a * (finrank k (f.maxGenEigenspace a) : k)) := by
  let X := f.maxGenEigenspace a
  let u := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) a)
  have hn : IsNilpotent (u - a • (LinearMap.id : X →ₗ[k] X)) := by
    convert f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a using 1
  have h := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [map_sub,map_smul,trace_id,sub_eq_zero,smul_eq_mul] at h
  have he : (twist f φ ∘ₗ f).restrict (preserves f φ a) = φ a • u := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (on_space f φ (f.mapsTo_maxGenEigenspace_of_comm
      (Commute.refl _) a x.property))
  rw [he,map_smul,h,smul_eq_mul]

theorem trace_twist :
    trace k _ (twist f φ ∘ₗ f) = ∑ a ∈ (finite f).toFinset,
      φ a * (a * (finrank k (f.maxGenEigenspace a) : k)) := by
  rw [trace_eq_sum_trace_restrict' (internal f) (finite f) (preserves f φ)]
  exact Finset.sum_congr rfl fun a _ => trace_block f φ a

end
end Commuting.Cartan
