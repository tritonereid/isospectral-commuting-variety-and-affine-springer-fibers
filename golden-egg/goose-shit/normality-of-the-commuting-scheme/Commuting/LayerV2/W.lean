import Commuting.Exterior

/-! Exterior powers in all integral degrees, with zero in negative degrees. -/
namespace Commuting.LayerV2
open Exterior ExteriorAlgebra Module
noncomputable section
universe u
variable {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]

def W (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M] (p : ℤ) :
    Submodule A (ExteriorAlgebra A M) :=
  if 0 ≤ p then ⋀[A]^p.toNat M else ⊥

@[simp] theorem W_nat (p : ℕ) : W A M p = ⋀[A]^p M := by simp [W]

theorem W_neg {p : ℤ} (h : p < 0) : W A M p = ⊥ := if_neg (not_le.mpr h)

theorem W_zero {p : ℤ} (h : p < 0) {x : ExteriorAlgebra A M} (hx : x ∈ W A M p) :
    x = 0 := by rw [W_neg h] at hx; exact hx

theorem W_degree {p : ℤ} {x : ExteriorAlgebra A M} (hx : x ∈ W A M p) :
    x ∈ ⋀[A]^p.toNat M := by
  unfold W at hx
  split at hx
  · exact hx
  · rw [show x = 0 from hx]; exact zero_mem _

theorem W_lowers (d : Dual A M) {p q : ℤ} (h : p=q+1)
    {x : ExteriorAlgebra A M} (hx : x ∈ W A M p) : contraction d x ∈ W A M q := by
  by_cases hq : 0 ≤ q
  · rw [W,if_pos hq]
    apply lowers
    rw [show q.toNat + 1 = p.toNat by omega]
    exact W_degree hx
  have he := W_degree hx
  rw [show p.toNat = 0 by omega,exteriorPower,pow_zero,Submodule.mem_one] at he
  obtain ⟨c,rfl⟩ := he
  rw [contraction,CliffordAlgebra.contractLeft_algebraMap]
  exact zero_mem _

def δ (d : Dual A M) (p q : ℤ) (h : p=q+1) : W A M p →ₗ[A] W A M q :=
  ((contraction d).comp (W A M p).subtype).codRestrict _ (fun x => W_lowers d h x.property)

def res (f : M →ₗ[A] N) (p : ℤ) : W A M p →ₗ[A] W A N p :=
  ((ExteriorAlgebra.map f).toLinearMap.comp (W A M p).subtype).codRestrict (W A N p) fun x => by
    by_cases hp : 0 ≤ p
    · rw [W,if_pos hp]
      exact map_degree f (W_degree x.property)
    change ExteriorAlgebra.map f x.val ∈ W A N p
    rw [W_zero (lt_of_not_ge hp) x.property,map_zero]
    exact zero_mem _

@[simp] theorem δ_val (d : Dual A M) (p q : ℤ) (h : p=q+1) (x : W A M p) :
    (δ d p q h x).val = contraction d x.val := rfl

@[simp] theorem res_val (f : M →ₗ[A] N) (p : ℤ) (x : W A M p) :
    (res f p x).val = ExteriorAlgebra.map f x.val := rfl

end
end Commuting.LayerV2
