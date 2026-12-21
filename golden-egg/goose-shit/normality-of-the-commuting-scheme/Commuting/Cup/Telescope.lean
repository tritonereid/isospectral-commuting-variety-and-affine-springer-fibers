import Commuting.Cup.Cuts

namespace Commuting.Cup
open Finset
noncomputable section
variable {I M : Type*} [LinearOrder I] [AddCommGroup M]

def jump (g : Finset I → Finset I → M) (s : Finset I) (i : I) : M :=
  g (pre s i) (back s i) - g (front s i) (post s i)

theorem telescope (s : Finset I) (g : Finset I → Finset I → M) :
    ∑ i ∈ s, jump g s i = g ∅ s - g s ∅ := by
  induction s using Finset.induction_on_min generalizing g with
  | h0 => simp
  | step a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl _ (ha _ h)
    let f : Finset I → Finset I → M := fun t u => g (insert a t) u
    have ht : ∑ i ∈ s, jump g (insert a s) i = ∑ i ∈ s, jump f s i := by
      apply sum_congr rfl
      intro i hi
      have h := ha i hi
      simp [jump,pre,post,front,back,f,filter_insert,h,h.le,h.not_ge,h.not_gt]
    have hp : pre (insert a s) a = ∅ := by
      ext i
      simp only [pre,mem_filter,mem_insert,notMem_empty,iff_false]
      rintro ⟨rfl|h,hi⟩
      · exact lt_irrefl _ hi
      exact (ha _ h).not_gt hi
    have hb : back (insert a s) a = insert a s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact (ha _ h).le
    have hs : post (insert a s) a = s := by
      simp only [post,filter_insert,lt_self_iff_false,if_false]
      exact filter_true_of_mem ha
    rw [sum_insert hn,ht,ih,jump,hb,hs,front_eq _ (mem_insert_self _ _),hp]
    unfold f
    abel

end
end Commuting.Cup
