import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Ideal.Maps

/-! Separating the identity from the other group elements by a tensor.
The freeness condition is phrased on geometric points via the absence
of a maximal ideal containing all the differences for a nonidentity w. -/
namespace Commuting.Torsor
open scoped TensorProduct
noncomputable section
variable {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group W]
    (σ : W →* (S ≃ₐ[R] S))

def Free : Prop := ∀ w ≠ 1, ∀ m : Ideal S, m.IsMaximal → ∃ x : S, x - σ w x ∉ m

def component (w : W) : S ⊗[R] S →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) (σ w).toAlgHom (fun _ _ => Commute.all _ _)

@[simp] theorem component_tmul (w : W) (a b : S) :
    component σ w (a ⊗ₜ[R] b) = a * σ w b := rfl

theorem component_surjective (w : W) : Function.Surjective (component σ w) :=
  fun a => ⟨a ⊗ₜ[R] 1,by rw [component_tmul,map_one,mul_one]⟩

variable (free : Free σ)

include free in
theorem separate (w : W) (hw : w ≠ 1) :
    ∃ x, component σ 1 x = 1 ∧ component σ w x = 0 := by
  let I := (RingHom.ker (component σ w)).map (component σ 1)
  have hi : I = ⊤ := by
    by_contra h
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal I h
    obtain ⟨a,ha⟩ := free w hw m hm
    apply ha
    apply le
    rw [Ideal.mem_map_iff_of_surjective _ (component_surjective σ 1)]
    refine ⟨1 ⊗ₜ[R] a - σ w a ⊗ₜ[R] 1,?_,?_⟩
    · rw [RingHom.mem_ker,map_sub,component_tmul,component_tmul,map_one,one_mul,mul_one,sub_self]
    · rw [map_sub,component_tmul,component_tmul,map_one,map_one,one_mul,mul_one]
      rfl
  have h : (1:S) ∈ I := by rw [hi]; trivial
  obtain ⟨x,hx,e⟩ := (Ideal.mem_map_iff_of_surjective _ (component_surjective σ 1)).mp h
  exact ⟨x,e,hx⟩

variable [Fintype W] [DecidableEq W]

include free in
theorem indicator : ∃ d : S ⊗[R] S, ∀ w, component σ w d = if w = 1 then 1 else 0 := by
  have h (w : W) : ∃ x, component σ 1 x = 1 ∧ (w ≠ 1 → component σ w x = 0) := by
    by_cases hw : w = 1
    · exact ⟨1,map_one _,fun hn => (hn hw).elim⟩
    obtain ⟨x,hx,hy⟩ := separate σ free w hw
    exact ⟨x,hx,fun _ => hy⟩
  choose d e f using h
  refine ⟨∏ w, d w,fun w => ?_⟩
  rw [map_prod]
  split
  · subst w
    exact Finset.prod_eq_one fun _ _ => e _
  · next hn => exact Finset.prod_eq_zero (Finset.mem_univ w) (f w hn)

include free in
theorem expansion :
    ∃ s : Finset (S × S), ∀ w, (∑ i : s, i.val.1 * σ w i.val.2) = if w = 1 then 1 else 0 := by
  obtain ⟨d,hd⟩ := indicator σ free
  obtain ⟨s,rfl⟩ := TensorProduct.exists_finset d
  refine ⟨s,fun w => ?_⟩
  have he := hd w
  rw [map_sum] at he
  exact (Finset.sum_attach s (fun i => i.1 * σ w i.2)).trans he
end
end Commuting.Torsor
