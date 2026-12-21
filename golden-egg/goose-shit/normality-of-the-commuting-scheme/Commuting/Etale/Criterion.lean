import Commuting.Etale.Fixed
import Commuting.Torsor.Splitting
import Commuting.Chevalley.Specialize
import Mathlib.RingTheory.FinitePresentation

/-! Criterion for an action to be a torsor over a normal principal open.
The ramification condition is tested on closed points. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable (k : Type*) [Field k] {R S W : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra k S] [Group W] (d : R) (σ : W →* (S ≃ₐ[R] S))

def FreeOver : Prop := ∀ (φ : S →ₐ[k] k), φ (algebraMap R S d) ≠ 0 →
  ∀ w, (∀ z, φ (σ w z) = φ z) → w = 1

variable [IsAlgClosed k] [Algebra.FiniteType k S]

omit [IsAlgClosed k] in
theorem finiteTypeOver : Algebra.FiniteType k (Over S d) := by
  letI : Algebra.FinitePresentation S (Over S d) := Away.finitePresentation (algebraMap R S d)
  exact Algebra.FiniteType.trans (S := S) inferInstance inferInstance

theorem free_of_points (hf : FreeOver k d σ) : Free (localized d σ) := by
  letI := finiteTypeOver k (S := S) d
  intro w hw m hm
  obtain ⟨j,hj⟩ := Descent.closedPoint k (Over S d) k m
  let i := IsScalarTower.toAlgHom k S (Over S d)
  have hd : (j.comp i) (algebraMap R S d) ≠ 0 :=
    ((Away.algebraMap_isUnit (S := Over S d) (algebraMap R S d)).map j).ne_zero
  by_contra! hn
  apply hw (hf (j.comp i) hd w ?_)
  intro z
  have h := (hj _).mpr (hn (algebraMap S (Over S d) z))
  rw [map_sub,localized_apply,sub_eq_zero] at h
  exact h.symm

theorem of_regular [IsDomain S] [IsDomain (Localization.Away d)]
    [IsIntegrallyClosed (Localization.Away d)] [Algebra.IsIntegral R S]
    (nil : ∀ a : R, algebraMap R S a = 0 → IsNilpotent a)
    (bir : RationalFixed σ) (hf : FreeOver k d σ) :
    Cover (localized d σ) :=
  ⟨base_injective d nil,fixed_over d nil σ bir,free_of_points k d σ hf⟩

end
end Commuting.Torsor
