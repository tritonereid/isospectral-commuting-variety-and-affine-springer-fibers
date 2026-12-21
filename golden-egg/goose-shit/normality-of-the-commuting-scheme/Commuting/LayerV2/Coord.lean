import Commuting.LayerV2.W
import Commuting.LayerV2.Local

namespace Commuting.LayerV2
open Exterior ExteriorAlgebra Module
noncomputable section
universe u
variable {A M T N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup T] [Module A T] [AddCommGroup N] [Module A N] {r : ℕ}
    (D : Splitting A T N M) (b : Basis (Fin r) A T)

theorem read_mem (p : ℤ) (j : ℕ) (s : Fin j ↪o Fin r) (x : W A M p) :
    read D b j s x.val ∈ W A N (p-j) := by
  by_cases hp : 0 ≤ p
  · apply induction D b (fun z => read D b j s z ∈ W A N (p-j)) _ _ _ (W_degree x.property)
    · rw [map_zero]; exact zero_mem _
    · intro u v hu hv; rw [map_add]; exact add_mem hu hv
    intro i q hi t w
    by_cases he : i = j
    · subst i
      by_cases h : t = s
      · subst t
        rw [read_put,show p-j = (q:ℤ) by omega,W_nat]
        exact w.property
      rw [read_put_other D b j s t h]
      exact zero_mem _
    rw [read_put_ne D b s t he]
    exact zero_mem _
  rw [W_zero (lt_of_not_ge hp) x.property,map_zero]
  exact zero_mem _

theorem put_mem (p : ℤ) (j : ℕ) (s : Fin j ↪o Fin r) (x : W A N (p-j)) :
    put D b j s x.val ∈ W A M p := by
  by_cases hp : 0 ≤ p-j
  · rw [W,if_pos (show 0 ≤ p by omega),show p.toNat = j+(p-j).toNat by omega]
    exact put_degree D b j s ⟨_,W_degree x.property⟩
  rw [W_zero (lt_of_not_ge hp) x.property,map_zero]
  exact zero_mem _

theorem expand (p : ℤ) (x : W A M p) :
    ∑ i ∈ Finset.range (p.toNat+1), ∑ t, put D b i t (read D b i t x.val) = x.val := by
  refine induction D b (fun z =>
    ∑ i ∈ Finset.range (p.toNat+1), ∑ t, put D b i t (read D b i t z) = z)
    (by simp) ?_ ?_ (W_degree x.property)
  · intro u v hu hv
    simp only [map_add,Finset.sum_add_distrib,hu,hv]
  intro j q hj s w
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
      Finset.sum_eq_single_of_mem s (Finset.mem_univ _),read_put]
  · intro t _ ht; rw [read_put_other D b j t s ht.symm,map_zero]
  intro i _ hi
  exact Finset.sum_eq_zero fun t _ => by rw [read_put_ne D b t s hi.symm,map_zero]

/-- Degree p decomposes as ΛʲT ⊗ Λᵖ⁻ʲN, indexed by the increasing tuples in a basis of T. -/
def coord (p : ℤ) : W A M p ≃ₗ[A] ∀ j : ℕ, (Fin j ↪o Fin r) → W A N (p-j) where
  toFun x j s := ⟨_,read_mem D b p j s x⟩
  map_add' x y := funext fun j => funext fun s => Subtype.ext (map_add (read D b j s) x.val y.val)
  map_smul' a x := funext fun j => funext fun s => Subtype.ext (map_smul (read D b j s) a x.val)
  invFun y := ⟨∑ i ∈ Finset.range (p.toNat+1), ∑ t, put D b i t (y i t).val,
    Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun t _ => put_mem D b p i t (y i t))⟩
  left_inv x := Subtype.ext (expand D b p x)
  right_inv y := by
    funext j s
    apply Subtype.ext
    change read D b j s (∑ i ∈ Finset.range (p.toNat+1), ∑ t, put D b i t (y i t).val) = _
    simp only [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _),read_put]
      intro t _ ht; rw [read_put_other D b j s t ht]
    · intro i _ hi
      exact Finset.sum_eq_zero fun t _ => read_put_ne D b s t hi _
    intro hj
    rw [Finset.mem_range] at hj
    exact Finset.sum_eq_zero fun t _ => by rw [W_zero (by omega : p-j < 0) (y j t).property,map_zero,map_zero]

@[simp] theorem coord_val (p : ℤ) (x : W A M p) (j : ℕ) (s : Fin j ↪o Fin r) :
    (coord D b p x j s).val = read D b j s x.val := rfl

end
end Commuting.LayerV2
