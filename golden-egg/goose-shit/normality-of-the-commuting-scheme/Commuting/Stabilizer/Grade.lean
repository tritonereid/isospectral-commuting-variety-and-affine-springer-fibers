import Commuting.Chevalley.Regular

/-! A chamber selected by a regular element. An automorphism fixing
that element and normalizing the Cartan preserves the positive part. -/
namespace Commuting.Flag
open Module LieAlgebra LieModule
noncomputable section
variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]

theorem compatible_chamber (h : H) (reg : Regular H h) :
    ∃ C : Chamber H, ∀ α β : H → k, α h = β h → C.grade α = C.grade β := by
  let U := Module.Dual ℚ k
  let p : Roots H → U →ₗ[ℚ] ℚ := fun α => Module.Dual.eval ℚ k (α.val h)
  have proper (α : Roots H) : LinearMap.ker (p α) ≠ ⊤ := by
    intro he
    apply reg α
    exact (forall_dual_apply_eq_zero_iff ℚ _).mp fun l =>
      DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) l
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun α => LinearMap.ker (p α)) proper
  let t : (H → k) →+ ℚ := {
    toFun α := v (α h)
    map_zero' := map_zero v
    map_add' α β := map_add v (α h) (β h) }
  exact ⟨⟨t,hv⟩,fun _ _ he => congrArg v he⟩

omit [CharZero k] in
theorem fixed_chamber [Group G] (A : Adjoint k L G) (g : A.normalizer H)
    (D : Diagonal H) (h : H) (fixed : A.act g h = h)
    (C : Chamber H) (compat : ∀ α β : H → k, α h = β h → C.grade α = C.grade β) :
    ∀ x ∈ C.pos, A.act g x ∈ C.pos := by
  let f := (A.act g).toLinearEquiv.toLinearMap
  change C.pos ≤ C.pos.comap f
  apply C.le
  intro α x hα hx
  let β := fun t : H => α (A.linear H g⁻¹ t)
  have hb : A.act g x ∈ rootSpace H β := by
    apply weightSpace_le_genWeightSpace L _
    rw [mem_weightSpace]
    intro t
    change ⁅(t:L),A.act g x⁆ = β t • A.act g x
    have e : A.act g (A.linear H g⁻¹ t) = t := A.inv' _ _
    rw [← e,← LieEquiv.map_lie,D hx,equiv_smul]
  have he : α h = β h := by
    apply congrArg α
    apply Subtype.ext
    exact ((congrArg (A.act (g:G)⁻¹) fixed.symm).trans (A.inv _ _)).symm
  exact C.mem hb ((compat α β he) ▸ hα)

end
end Commuting.Flag
