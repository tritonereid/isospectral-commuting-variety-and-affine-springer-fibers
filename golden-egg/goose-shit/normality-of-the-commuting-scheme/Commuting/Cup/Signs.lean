import Commuting.Cup.Telescope

namespace Commuting.Cup
open Finset FibreModel Nerve
noncomputable section
variable {I R M : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M]

theorem add_cuts (s : Finset I) (i : I) (f : I → M) :
    ∑ j ∈ pre s i, f j + ∑ j ∈ post s i, f j = ∑ j ∈ s.erase i, f j := by
  have h : (s.erase i).filter (· < i) = pre s i := by
    ext j
    simp only [pre,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne,h.1⟩,h.2⟩⟩
  have h' : (s.erase i).filter (fun j => ¬ j < i) = post s i := by
    ext j
    simp only [post,mem_filter,mem_erase,not_lt]
    exact ⟨fun h => ⟨h.1.2,lt_of_le_of_ne h.2 h.1.1.symm⟩,fun h => ⟨⟨h.2.ne',h.1⟩,h.2.le⟩⟩
  rw [← h,← h',sum_filter_add_sum_filter_not]

theorem swap_sum (s : Finset I) (f : I → I → M) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = ∑ j ∈ s, ∑ i ∈ s.erase j, f i j := by
  have a (f : I → I → M) :
      ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    exact eq_sub_of_add_eq (sum_erase_add s _ hi)
  rw [a,a (fun i j => f j i),sum_comm]

theorem sign_pivot (s : Finset I) {i : I} (hi : i ∈ s) :
    (-1:R)^(front s i).card = -sign R s i := by
  rw [front_card _ hi,pow_succ,mul_neg_one]
  rfl

variable {N W : Type*} [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
    (μ : M →ₗ[R] N →ₗ[R] W) (x : Finset I → M) (y : Finset I → N)
    (s : Finset I) {i : I}

def diff (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (x : Finset I → V) (s : Finset I) := ∑ j ∈ s, sign R s j • x (s.erase j)

def atCut (i : I) := μ (x (front s i)) (y (back s i))
def product := ∑ i ∈ s, atCut μ x y s i

theorem in_front (hi : i ∈ s) :
    atCut μ (diff R x) y s i =
      sign R s i • μ (x (pre s i)) (y (back s i)) +
        ∑ j ∈ pre s i, sign R s j • atCut μ x y (s.erase j) i := by
  have h : i ∈ front s i := mem_filter.mpr ⟨hi,le_rfl⟩
  rw [atCut,diff,← add_sum_erase _ _ h,erase_front,sign_front s le_rfl,
    map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : j < i := (mem_filter.mp hj).2
  rw [sign_front _ he.le,map_smul,LinearMap.smul_apply,atCut,front_erase,back_fixed _ he]

theorem in_back (hi : i ∈ s) :
    sign R s i • atCut μ x (diff R y) s i =
      sign R s i • μ (x (front s i)) (y (post s i)) +
        ∑ j ∈ post s i, sign R s j • atCut μ x y (s.erase j) i := by
  have h : i ∈ back s i := mem_filter.mpr ⟨hi,le_rfl⟩
  rw [atCut,diff,← add_sum_erase _ _ h,erase_back,map_add,map_sum,map_smul,smul_add,
    smul_smul,sign_back s le_rfl,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : i < j := (mem_filter.mp hj).2
  rw [map_smul,smul_smul,sign_back _ he.le,atCut,back_erase,front_fixed _ he]

end
end Commuting.Cup
