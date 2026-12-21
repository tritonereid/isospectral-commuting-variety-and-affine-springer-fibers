import Commuting.Syzygy.Bound

/-! Assemble a doubly bounded sequence of slots by descending from
the right-hand end of the cohomological range. -/
namespace Commuting.Syzygy
open CategoryTheory Module Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R] {K : Koszul.Complex R} {i : ℤ}

theorem empty_link (U : Slot K i) (S : Slot K (i+1))
    [Subsingleton U.term] [Subsingleton S.term] : Nonempty (Link U S) := by
  refine ⟨0,Subsingleton.elim _ _,Subsingleton.elim _ _,fun x => ?_⟩
  rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero,map_zero]

variable [IsNoetherianRing R] (H : Coherent K) {d : ℕ} (ht : Terminates R d)

def thread (i : ℤ) : Done H d i :=
  if hi : H.b ≤ i then endSlot H d i hi else
    (predecessor H d ht (thread (i+1))).choose
termination_by (H.b - i).toNat
decreasing_by omega

theorem top_empty (i : ℤ) (hi : H.b ≤ i) :
    Subsingleton (thread H ht i).val.term := by
  rw [thread,dif_pos hi]
  exact endSlot_empty H d i hi

theorem links (i : ℤ) : Nonempty (Link (thread H ht i).val (thread H ht (i+1)).val) := by
  by_cases hi : H.b ≤ i
  · haveI := top_empty H ht i hi
    haveI := top_empty H ht (i+1) (by omega)
    exact empty_link _ _
  rw [thread,dif_neg hi]
  exact (predecessor H d ht (thread H ht (i+1))).choose_spec

structure Sequence (K : Koszul.Complex R) where
  s : ∀ i : ℤ, Slot K i
  d : ∀ i : ℤ, Link (s i) (s (i+1))
  lower : ∃ m : ℕ, ∀ i : ℤ, i ≤ -(m:ℤ) → Subsingleton (s i).term
  upper : ∃ m : ℕ, ∀ n ≥ m, Subsingleton (s (n:ℤ)).term

def resolve : Sequence K where
  s i := (thread H ht i).val
  d i := (links H ht i).some
  lower := ⟨(d+2-H.a).toNat,fun i hi => (thread H ht i).property.finished (by omega)⟩
  upper := ⟨H.b.toNat,fun n hn => top_empty H ht n (by omega)⟩

end
end Commuting.Syzygy
