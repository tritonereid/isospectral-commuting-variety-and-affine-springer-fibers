import Commuting.Richardson.Dimension
import Commuting.Richardson.Stable

/-! Rank comparison. Equality forces the linear relation from the second
coordinate to lie in the span of the vertically constant relations. Taking
its vertical derivatives proves dominance of the first projection. -/
namespace Commuting.Richardson
open Module MvPolynomial
noncomputable section
universe u
variable {k K ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype ι]
    (x y : ι → K) (C : Submodule K (ι → K))

theorem projection
    (vertical : ∀ d : Derivation k K K, values x k d = 0 → values y k d ∈ C) :
    finrank K (LinearMap.range (values (Sum.elim x y) k)) ≤
      finrank K C + finrank K (LinearMap.range (values x k)) := by
  apply projection_bound
  · rintro _ ⟨z,rfl⟩
    obtain ⟨d,hd⟩ := z.val.property
    have he : values x k d = 0 := by
      funext i
      exact (congrFun hd (.inl i)).trans (congrFun (LinearMap.mem_ker.mp z.property) i)
    exact (show values y k d = right _ z from funext fun i => congrFun hd (.inr i)) ▸ vertical d he
  · rintro _ ⟨z,rfl⟩
    obtain ⟨d,hd⟩ := z.property
    exact ⟨d,funext fun i => congrFun hd (.inl i)⟩

variable (R : Submodule K (ι → K)) (B : (ι → K) ≃ₗ[K] (ι → K))

theorem dominance
    (lower : Fintype.card ι + finrank K R ≤ finrank K (LinearMap.range (values (Sum.elim x y) k)))
    (vertical : ∀ d : Derivation k K K, values x k d = 0 → values y k d ∈ C)
    (full : ∀ w ∈ C, ∃ d : Derivation k K K, values x k d = 0 ∧ values y k d = w)
    (hd : ∀ d : Derivation k K K, values (B y) k d = B (values y k d))
    (hy : B y ∈ R)
    (perp : ∀ d : Derivation k K K, (∀ s ∈ constantPart x R k, s ⬝ᵥ values x k d = 0) →
      ∀ c ∈ C, (B (values x k d)) ⬝ᵥ c = 0) :
    Function.Surjective (values x k) := by
  let U := LinearMap.range (values x k)
  let S := constantPart x R k
  have h₁ := lower.trans (projection x y C vertical)
  have h₂ : finrank K C + finrank K U ≤ Fintype.card ι + finrank K S :=
    bound S C U B (by rintro _ ⟨d,rfl⟩; exact perp d)
  have hR : S = R := Submodule.eq_of_le_of_finrank_le (constant_le x R k)
    (Nat.le_of_add_le_add_left (h₁.trans h₂))
  have hB : C.map B.toLinearMap ≤ S := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨d,hx,rfl⟩ := full w hw
    change B (values y k d) ∈ S
    rw [← hd]
    exact stable x R d hx (show B y ∈ S from hR.symm ▸ hy)
  have hc : finrank K C ≤ finrank K R := by
    rw [← hR,(B.submoduleMap C).finrank_eq]
    exact Submodule.finrank_mono hB
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  have he : finrank K (LinearMap.range (values x k)) ≤ Fintype.card ι := by
    simpa using (LinearMap.range (values x k)).finrank_le
  omega
end
end Commuting.Richardson
