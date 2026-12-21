import Commuting.FibreModel.Nerve
import Mathlib.Algebra.Exact

/-! If one member contains the entire base, the Čech complex is
split. For a cycle x, use the component with the extra index i to
construct a primitive y. The remainder x - δ y is a cycle vanishing
on every intersection involving i, hence zero. -/
namespace Commuting.FibreModel.Nerve
open Finset
noncomputable section
universe u v w
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I] [Fintype I]
    (P : Nerve.{u,v,w} R I) (i : I)

def Full : Prop :=
  ∀ s : Finset I, i ∉ s → Function.Bijective (P.res s (insert i s) (subset_insert i s))

theorem boundary_at (x : P.Sections) (s : Finset I) (hi : i ∉ s)
    (hx : ∀ t, i ∈ t → x t = 0) :
    P.boundary x (insert i s) =
      sign R (insert i s) i • P.res s (insert i s) (subset_insert i s) (x s) := by
  rw [boundary_apply,Finset.sum_apply,sum_eq_single i]
  · rw [part_mem _ _ (mem_insert_self i s)]
    exact congrArg (_ • ·) (P.res_eq x (erase_insert hi))
  · intro j _ hj
    by_cases h : j ∈ insert i s
    · rw [part_mem _ _ h,hx _ (mem_erase.mpr ⟨Ne.symm hj,mem_insert_self _ _⟩),
        map_zero,smul_zero]
    exact part_notMem _ _ h
  · intro h
    exact (h (mem_univ _)).elim

theorem full_zero (h : P.Full i) (z : P.Sections) (hz : P.boundary z = 0)
    (hz' : ∀ t, i ∈ t → z t = 0) : z = 0 := by
  funext s
  by_cases hi : i ∈ s
  · exact hz' s hi
  apply (h s hi).1
  have e := congrFun hz (insert i s)
  rw [boundary_at _ i z s hi hz',Pi.zero_apply] at e
  have g := congrArg (sign R (insert i s) i • ·) e
  dsimp only at g
  rw [smul_smul,sign_square,one_smul,smul_zero] at g
  rw [g,Pi.zero_apply,map_zero]

theorem full_exact (h : P.Full i) : Function.Exact P.boundary P.boundary := by
  intro x
  constructor
  · intro hx
    classical
    let y : P.Sections := fun s => if hi : i ∈ s then 0 else
      ((h s hi).2 (sign R (insert i s) i • x (insert i s))).choose
    have hy (t : Finset I) (ht : i ∈ t) : y t = 0 := dif_pos ht
    have he (t : Finset I) (ht : i ∈ t) : P.boundary y t = x t := by
      obtain ⟨s,hi,rfl⟩ : ∃ s : Finset I, i ∉ s ∧ insert i s = t :=
        ⟨_,notMem_erase i t,insert_erase ht⟩
      rw [boundary_at _ i y s hi hy]
      have hu : P.res s (insert i s) (subset_insert i s) (y s) =
          sign R (insert i s) i • x (insert i s) := by
        dsimp only [y]
        rw [dif_neg hi]
        exact ((h s hi).2 _).choose_spec
      rw [hu,smul_smul,sign_square,one_smul]
    refine ⟨y,sub_eq_zero.mp (P.full_zero i h _ ?_ ?_)⟩
    · rw [map_sub,hx,boundary_square,sub_zero]
    · intro t ht
      rw [Pi.sub_apply,he t ht,sub_self]
  · rintro ⟨y,rfl⟩
    exact P.boundary_square y

end
end Commuting.FibreModel.Nerve
