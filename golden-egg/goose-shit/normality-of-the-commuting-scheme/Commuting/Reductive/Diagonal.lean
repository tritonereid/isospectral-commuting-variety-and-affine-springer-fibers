import Commuting.Reductive.Splitting

/-! Cartan subalgebras descend to the central quotient. Semisimplicity
on the quotient gives diagonalization on the original Lie algebra. -/
namespace Commuting.Reductive
open LieAlgebra LieModule Module Flag
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]

abbrev image := H.map (projection k L)

omit [H.IsCartanSubalgebra] in
theorem image_mem (x : L) (hx : x ∈ H) : p k L x ∈ image H := ⟨x,hx,rfl⟩

def onCartan : H →ₗ⁅k⁆ (image H) where
  toFun x := ⟨p k L x,image_mem H x x.property⟩
  map_add' x y := Subtype.ext (map_add (p k L) (x:L) (y:L))
  map_smul' r x := Subtype.ext (map_smul (p k L) r (x:L))
  map_lie' := rfl

omit [H.IsCartanSubalgebra] in
theorem cartan_surjective : Function.Surjective (onCartan H) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨⟨y,hy⟩,rfl⟩

theorem contains_center (x : L) (hx : p k L x = 0) : x ∈ H := by
  apply (show H.normalizer ≤ H by rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing])
  rw [LieSubalgebra.mem_normalizer_iff]
  intro y _
  rw [commutes k L x y hx]
  exact H.zero_mem

theorem image_iff (x : L) : p k L x ∈ image H ↔ x ∈ H := by
  refine ⟨?_,image_mem H x⟩
  rintro ⟨y,hy,he⟩
  change p k L y = p k L x at he
  simpa using H.add_mem (contains_center H (x-y) (by rw [map_sub,he,sub_self])) hy

theorem cartan : (image H).IsCartanSubalgebra where
  nilpotent := Function.Surjective.lieAlgebra_isNilpotent (cartan_surjective H)
  self_normalizing := by
    refine le_antisymm ?_ (image H).le_normalizer
    intro x hx
    obtain ⟨y,rfl⟩ := p_surjective k L x
    rw [image_iff]
    apply (show H.normalizer ≤ H by rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing])
    rw [LieSubalgebra.mem_normalizer_iff]
    intro z hz
    rw [← image_iff,p_lie]
    exact ((image H).mem_normalizer_iff _).mp hx _ (image_mem H z hz)

theorem gen_map (x y : L) (a : k) (hy : y ∈ (ad k L x).maxGenEigenspace a) :
    p k L y ∈ (ad k (Q k L) (p k L x)).maxGenEigenspace a := by
  rw [Module.End.mem_maxGenEigenspace] at hy ⊢
  obtain ⟨n,hn⟩ := hy
  have he (i : ℕ) :
      ((ad k (Q k L) (p k L x) - a • 1)^i) (p k L y) = p k L (((ad k L x - a • 1)^i) y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ' (ad k L x - _),Module.End.mul_apply,Module.End.mul_apply,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,ad_apply,
        map_sub,map_smul,p_lie]
  exact ⟨n,by rw [he,hn,map_zero]⟩

variable [FiniteDimensional k L] [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]

theorem diagonal : Diagonal H := by
  haveI := quotient_killing k L
  haveI := cartan H
  intro α x hx h
  have hm : x ∈ (ad k L h).maxGenEigenspace (α h) :=
    genWeightSpace_le_genWeightSpaceOf L h α hx
  have hq := gen_map _ _ _ hm
  rw [(IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra
    (image_mem H h h.property)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff,ad_apply] at hq
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (disjoint k L)
  · exact (p_eq_zero k L _).mp (by rw [map_sub,map_smul,p_lie,hq,sub_self])
  apply (D k L).sub_mem (bracket k L _ _)
  by_cases he : α h = 0
  · rw [he,zero_smul]; exact (D k L).zero_mem
  obtain ⟨y,hy⟩ := Cartan.preimage _ _ he _ hm
  rw [← hy,ad_apply]
  exact (D k L).smul_mem _ (bracket k L _ _)

end
end Commuting.Reductive
