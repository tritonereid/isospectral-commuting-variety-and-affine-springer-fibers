import Commuting.Eigen
import Mathlib.LinearAlgebra.DFinsupp

/-! The homogeneous parts of any invariant subspace can be extracted
one at a time. Each unwanted weight is killed by subtracting a
suitable scalar from a suitable torus operator. -/
namespace Commuting.WeightV2
open Finset
noncomputable section

abbrev Index := ℕ × ℕ
abbrev Tor (k : Type*) [Field k] := kˣ × kˣ
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (T : Tor k → E →ₗ[k] E)

def eig (i : Index) : Submodule k E where
  carrier := {x | ∀ g : Tor k, T g x = eigenvalue g.1 g.2 i • x}
  zero_mem' g := by rw [map_zero,smul_zero]
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx g,hy g,smul_add]
  smul_mem' := by
    intro a x hx g
    rw [map_smul,hx g,smul_comm]

theorem eig_iff (i : Index) (x : E) :
    x ∈ eig T i ↔ ∀ g : Tor k, T g x = eigenvalue g.1 g.2 i • x := Iff.rfl

def parts := ⨆ i, eig T i

theorem decomposition (x : E) (h : x ∈ parts T) :
    ∃ (s : Finset Index) (f : Index → E), (∀ i, f i ∈ eig T i) ∧ ∑ i ∈ s, f i = x := by
  obtain ⟨f,hf,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  exact ⟨f.support,f,hf,he⟩

variable [CharZero k] (U : Submodule k E) (stable : ∀ g x, x ∈ U → T g x ∈ U)
include stable in
theorem separate_part (i : Index) (s : Finset Index) (hi : i ∉ s)
    (x : E) (hx : x ∈ eig T i)
    (f : Index → E) (hf : ∀ j, f j ∈ eig T j)
    (hm : x + ∑ j ∈ s, f j ∈ U) : x ∈ U := by
  induction s using Finset.induction_on generalizing x f with
  | empty => simpa using hm
  | @insert j s hj ih =>
    have hne : i ≠ j := fun he => hi (mem_insert.mpr (.inl he))
    obtain ⟨u,v,huv⟩ : ∃ u v : kˣ, eigenvalue u v i ≠ eigenvalue u v j := by
      by_contra! bad
      exact hne (separate bad)
    let g : Tor k := (u,v)
    let b := eigenvalue u v j
    have h := U.sub_mem (stable g _ hm) (U.smul_mem b hm)
    rw [map_add,map_sum,smul_add,smul_sum,add_sub_add_comm,← sum_sub_distrib,sum_insert hj,
      (eig_iff T j _).mp (hf j) g,show eigenvalue g.1 g.2 j = b from rfl,
      sub_self,zero_add] at h
    have kx := (eig_iff T i _).mp hx g
    change T g x = eigenvalue u v i • x at kx
    rw [kx,← sub_smul] at h
    have hy := ih (fun h => hi (mem_insert_of_mem h)) _ ((eig T i).smul_mem _ hx)
      (fun l => T g (f l) - b • f l) (by
        intro l
        dsimp only
        rw [(eig_iff T l _).mp (hf l) g]
        exact (eig T l).sub_mem ((eig T l).smul_mem _ (hf l)) ((eig T l).smul_mem _ (hf l))) h
    have hn : eigenvalue u v i - b ≠ 0 := sub_ne_zero.mpr huv
    simpa only [smul_smul, inv_mul_cancel₀ hn,one_smul] using U.smul_mem (eigenvalue u v i-b)⁻¹ hy

include stable in
theorem decompose_mem (x : E) (full : x ∈ parts T) (hx : x ∈ U) :
    ∃ (s : Finset Index) (f : Index → E), (∀ i, f i ∈ eig T i) ∧
      (∀ i ∈ s, f i ∈ U) ∧ ∑ i ∈ s, f i = x := by
  obtain ⟨s,f,hf,he⟩ := decomposition T x full
  refine ⟨s,f,hf,fun i hi => ?_,he⟩
  apply separate_part T U stable i (s.erase i) (notMem_erase _ _) _ (hf i) f hf
  rwa [add_sum_erase _ _ hi,he]

include stable in
theorem exists_eigen {x : E} (full : x ∈ parts T) (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ i y, y ∈ eig T i ∧ y ∈ U ∧ y ≠ 0 := by
  obtain ⟨s,f,hf,hu,he⟩ := decompose_mem T U stable x full hx
  by_contra! h
  exact hne (he.symm.trans (sum_eq_zero (fun i hi => h i _ (hf i) (hu i hi))))

end
end Commuting.WeightV2
