import Commuting.Reductive.Nilpotent
import Mathlib.Algebra.Lie.Killing

/-! The spectral twist of an inner derivation is again a derivation.
Its image is contained in that of the inner derivation. -/
namespace Commuting.Cartan
open Module LinearMap LieAlgebra LieModule
noncomputable section
variable {k L : Type*} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (φ : k →+ k)

section Linear
variable {V : Type*} [AddCommGroup V] [Module k V]
    (f : Module.End k V) (a : k) (ha : a ≠ 0)

include ha in
omit [IsAlgClosed k] in
theorem preimage (x : V) (h : x ∈ f.maxGenEigenspace a) : x ∈ LinearMap.range f := by
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace f a x).mp h
  clear h
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hn
    rw [hn]; exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hn
    have he := (LinearMap.range f).sub_mem (LinearMap.mem_range_self f x) (ih _ hn)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_sub_cancel] at he
    simpa [smul_smul,ha] using (LinearMap.range f).smul_mem a⁻¹ he

variable [FiniteDimensional k V]

theorem twist_range (x : V) : twist f φ x ∈ LinearMap.range f := by
  have hx : x ∈ ⨆ μ, f.maxGenEigenspace μ := by rw [f.iSup_maxGenEigenspace_eq_top]; trivial
  induction hx using Submodule.iSup_induction' f.maxGenEigenspace with
  | mem a x hx =>
    rw [on_space f φ hx]
    by_cases ha : a = 0
    · simp [ha]
    exact (LinearMap.range f).smul_mem _ (preimage _ _ ha x hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
end Linear

variable (z : L)

theorem derivation (x y : L) :
    twist (ad k L z) φ ⁅x,y⁆ =
      ⁅twist (ad k L z) φ x,y⁆ + ⁅x,twist (ad k L z) φ y⁆ := by
  have h (w : L) : w ∈ ⨆ a, (ad k L z).maxGenEigenspace a :=
    by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  have hx := h x
  induction hx using Submodule.iSup_induction' (ad k L z).maxGenEigenspace with
  | zero => simp
  | add x x' _ _ h₁ h₂ => rw [add_lie,map_add,h₁,h₂,map_add,add_lie,add_lie,add_add_add_comm]
  | mem a x hx =>
    have hy := h y
    induction hy using Submodule.iSup_induction' (ad k L z).maxGenEigenspace with
    | zero => simp
    | add y y' _ _ h₁ h₂ => rw [lie_add,map_add,h₁,h₂,map_add,lie_add,lie_add,add_add_add_comm]
    | mem b y hy =>
      have hxy : ⁅x,y⁆ ∈ (ad k L z).maxGenEigenspace (a+b) := lie_mem_maxGenEigenspace_toEnd hx hy
      rw [on_space _ _ hxy,on_space _ _ hx,on_space _ _ hy,map_add,add_smul,smul_lie,lie_smul]

theorem commutator (x : L) :
    ad k L (twist (ad k L z) φ x) =
      twist (ad k L z) φ * ad k L x - ad k L x * twist (ad k L z) φ := by
  ext y
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,ad_apply,ad_apply,
    ad_apply,derivation,add_sub_cancel_right]

theorem trace_lie (x y : L) :
    trace k L (twist (ad k L z) φ ∘ₗ ad k L ⁅x,y⁆) =
      killingForm k L (twist (ad k L z) φ x) y := by
  let d := twist (ad k L z) φ
  change trace k L (d * ad k L ⁅x,y⁆) = trace k L (ad k L (d x) * ad k L y)
  rw [LieHom.map_lie,Ring.lie_def,commutator,mul_sub,sub_mul,map_sub,map_sub,
    mul_assoc,mul_assoc,trace_mul_cycle' k d (ad k L y) (ad k L x)]

end
end Commuting.Cartan
