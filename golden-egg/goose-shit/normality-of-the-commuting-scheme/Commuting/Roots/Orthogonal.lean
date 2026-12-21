import Commuting.Roots.Parts

/-! The identification of the nilpotent fibre with the cotangent
fibre. The formula is proved on representatives of L / b. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]

/-- The property of the invariant form used in the comparison. -/
def RootPairing (H : LieSubalgebra k L) [H.IsCartanSubalgebra] (F : L ≃ₗ[k] Dual k L) :=
  ∀ ⦃α β : H → k⦄ ⦃x y : L⦄, x ∈ rootSpace H α → y ∈ rootSpace H β →
    α + β ≠ 0 → F x y = 0

theorem rootPairing_of_invariance (D : Diagonal H) (F : L ≃ₗ[k] Dual k L)
    (hf : ∀ a x y : L, F ⁅a,x⁆ y + F x ⁅a,y⁆ = 0) : RootPairing H F := by
  intro α β x y hx hy h
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  change α z + β z ≠ 0 at hz
  have H₁ := hf z x y
  rw [D hx z,D hy z,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,
    smul_eq_mul,← add_mul] at H₁
  exact (mul_eq_zero.mp H₁).resolve_left hz

variable [FiniteDimensional k L] [IsTriangularizable k H L]

def killingDual (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [IsKilling k L] : L ≃ₗ[k] Dual k L :=
  (killingForm k L).toDual (IsKilling.killingForm_nondegenerate k L)

theorem rootPairing_killing [IsKilling k L] : RootPairing H (killingDual k L) :=
  fun _ _ _ _ hx hy h => killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero k L H hx hy h

namespace Chamber
variable (C : Chamber H) {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)
include B
omit [FiniteDimensional k L] [IsTriangularizable k H L] in
theorem orthogonal {p q : ℚ → Prop} (h : ∀ a b, p a → q b → a+b ≠ 0)
    {x y : L} (hx : x ∈ C.part p) (hy : y ∈ C.part q) : F x y = 0 := by
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨α,hα,hx⟩ := hx
    obtain ⟨β,hβ,hy⟩ := hy
    exact B hx hy fun he => h _ _ hα hβ (by rw [← map_add,he,map_zero])
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => simp [hx,hy]
  | add_right _ _ _ _ _ _ hx hy => simp [hx,hy]
  | smul_left r _ _ _ _ hx => simp [hx]
  | smul_right r _ _ _ _ hx => simp [hx]

omit [FiniteDimensional k L] [IsTriangularizable k H L] in
theorem annihilates {x y : L} (hx : x ∈ C.pos) (hy : y ∈ C.up) : F x y = 0 :=
  C.orthogonal B (fun _ _ a b => (add_pos_of_pos_of_nonneg a b).ne') hx hy

theorem low_zero {x : L} (hx : x ∈ C.low) (h : ∀ y ∈ C.up, F x y = 0) : x = 0 := by
  apply F.injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  have hy : y ∈ C.up ⊔ C.neg := by rw [C.up_neg]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  have hz : F x b = 0 :=
    C.orthogonal B (fun _ _ u v => (add_neg_of_nonpos_of_neg u v).ne) hx hb
  rw [map_add,h a ha,hz,zero_add,LinearMap.zero_apply]

theorem mem_pos_iff {x : L} : x ∈ C.pos ↔ ∀ y ∈ C.up, F x y = 0 := by
  refine ⟨fun hx _ hy => C.annihilates B hx hy,fun h => ?_⟩
  have hx : x ∈ C.pos ⊔ C.low := by rw [C.pos_low]; trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have hz : v = 0 := by
    apply C.low_zero B hv
    intro y hy
    simpa only [map_add,LinearMap.add_apply,C.annihilates B hu hy,zero_add] using h y hy
  rwa [hz,add_zero]

theorem annihilator : C.pos.map F.toLinearMap = C.up.dualAnnihilator := by
  ext f
  obtain ⟨x,rfl⟩ := F.surjective f
  rw [Submodule.mem_dualAnnihilator,← C.mem_pos_iff B]
  exact ⟨fun ⟨y,hy,he⟩ => F.injective he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem disjoint : Disjoint H.toSubmodule C.pos := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have hx' : x ∈ rootSpace H 0 := by rw [rootSpace_zero_eq]; exact hx
  exact C.low_zero B (C.mem (p := (· ≤ 0)) hx' (by rw [map_zero]))
    (fun _ h => C.annihilates B hy h)

def cotangent : C.pos ≃ₗ[k] Dual k (L ⧸ C.up) :=
  (F.ofSubmodules _ _ (C.annihilator B)).trans C.up.dualQuotEquivDualAnnihilator.symm

theorem cotangent_apply (x : C.pos) (y : L) :
    C.cotangent B x (C.up.mkQ y) = F x y := by
  change C.cotangent B x (Submodule.Quotient.mk y) = _
  rw [← Submodule.dualQuotEquivDualAnnihilator_apply]
  simp only [cotangent,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem dimensions : finrank k C.pos = finrank k (L ⧸ C.up) := by
  rw [(C.cotangent B).finrank_eq,Subspace.dual_finrank_eq]

end Chamber
end
end Commuting.Flag
