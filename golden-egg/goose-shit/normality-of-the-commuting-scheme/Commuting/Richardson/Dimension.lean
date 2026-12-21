import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear algebra in the components argument. -/
namespace Commuting.Richardson
open Module
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

theorem bound (S C U : Submodule K (ι → K)) (B : (ι → K) ≃ₗ[K] (ι → K))
    (perp : ∀ u ∈ U, (∀ s ∈ S, s ⬝ᵥ u = 0) → ∀ c ∈ C, (B u) ⬝ᵥ c = 0) :
    finrank K C + finrank K U ≤ Fintype.card ι + finrank K S := by
  classical
  let e := dotProductEquiv K ι
  let F := S.map e.toLinearMap
  let W := F.dualCoannihilator
  let b := B.trans e
  have le : (U ⊓ W).map b.toLinearMap ≤ C.dualAnnihilator := by
    rintro _ ⟨v,hv,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    apply perp v hv.1
    exact fun s hs => (Submodule.mem_dualCoannihilator _).mp hv.2 (e s) ⟨s,hs,rfl⟩
  have h₁ := Submodule.finrank_mono le
  rw [← (b.submoduleMap (U ⊓ W)).finrank_eq] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  have h₃ := Subspace.finrank_add_finrank_dualCoannihilator_eq F
  change finrank K F + finrank K W = _ at h₃
  rw [show finrank K F = finrank K S from (e.submoduleMap S).finrank_eq.symm,
    Module.finrank_pi] at h₃
  rw [Module.finrank_pi] at h₂
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h₅ := (U ⊔ W).finrank_le
  rw [Module.finrank_pi] at h₅
  omega

def left (T : Submodule K (ι ⊕ ι → K)) : T →ₗ[K] (ι → K) where
  toFun z i := z.val (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right (T : Submodule K (ι ⊕ ι → K)) : LinearMap.ker (left T) →ₗ[K] (ι → K) where
  toFun z i := z.val.val (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem right_injective (T : Submodule K (ι ⊕ ι → K)) : Function.Injective (right T) := by
  intro z w h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  cases i with
  | inr i => exact congrFun h i
  | inl i =>
    have e : left T z.val = left T w.val := (LinearMap.mem_ker.mp z.property).trans
      (LinearMap.mem_ker.mp w.property).symm
    exact congrFun e i

theorem projection_bound (T : Submodule K (ι ⊕ ι → K)) (C U : Submodule K (ι → K))
    (vertical : LinearMap.range (right T) ≤ C) (hor : LinearMap.range (left T) ≤ U) :
    finrank K T ≤ finrank K C + finrank K U := by
  have h := Submodule.finrank_mono vertical
  rw [LinearMap.finrank_range_of_inj (right_injective T)] at h
  rw [← LinearMap.finrank_range_add_finrank_ker (left T),add_comm]
  exact Nat.add_le_add h (Submodule.finrank_mono hor)

end
end Commuting.Richardson
