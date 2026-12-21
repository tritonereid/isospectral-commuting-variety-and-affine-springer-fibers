import Commuting.FibreModel.Nerve
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! Combinatorics of the ordered Čech cup product. The terms at
which the vertex common to both faces is deleted telescope. -/
namespace Commuting.Cup
open Finset FibreModel
noncomputable section
variable {I R M : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M]

def front (s : Finset I) (i : I) := s.filter (· ≤ i)
def back (s : Finset I) (i : I) := s.filter (i ≤ ·)
def pre (s : Finset I) (i : I) := s.filter (· < i)
def post (s : Finset I) (i : I) := s.filter (i < ·)

variable (s : Finset I) {i j : I}

theorem erase_front : (front s i).erase i = pre s i := by
  ext a
  simp only [front,pre,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.2.1,lt_of_le_of_ne h.2.2 h.1⟩,fun h => ⟨h.2.ne,h.1,h.2.le⟩⟩

theorem erase_back : (back s i).erase i = post s i := by
  ext a
  simp only [back,post,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.2.1,lt_of_le_of_ne h.2.2 (Ne.symm h.1)⟩,fun h => ⟨h.2.ne',h.1,h.2.le⟩⟩

theorem front_eq (hi : i ∈ s) : front s i = insert i (pre s i) := by
  rw [← erase_front,insert_erase (show i ∈ front s i from mem_filter.mpr ⟨hi,le_rfl⟩)]

theorem back_eq (hi : i ∈ s) : back s i = insert i (post s i) := by
  rw [← erase_back,insert_erase (show i ∈ back s i from mem_filter.mpr ⟨hi,le_rfl⟩)]

theorem front_card (hi : i ∈ s) : (front s i).card = (pre s i).card + 1 := by
  rw [front_eq s hi,card_insert_of_notMem (by simp [pre])]

omit [LinearOrder I] in
theorem card_partition (p : I → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  simpa using (Finset.sum_filter_add_sum_filter_not s p (fun _ => (1:ℕ)))

theorem card_join (hi : i ∈ s) : (front s i).card + (back s i).card = s.card + 1 := by
  rw [front_card _ hi,add_right_comm]
  have h := card_partition (s := s) (· < i)
  simp only [not_lt] at h
  exact congrArg (· + 1) h

theorem front_erase : front (s.erase j) i = (front s i).erase j := by
  ext; simp [front,and_assoc]

theorem back_erase : back (s.erase j) i = (back s i).erase j := by
  ext; simp [back,and_assoc]

theorem front_fixed (h : i < j) : front (s.erase j) i = front s i := by
  rw [front_erase,erase_eq_of_notMem (by simp [front,h.not_ge])]

theorem back_fixed (h : j < i) : back (s.erase j) i = back s i := by
  rw [back_erase,erase_eq_of_notMem (by simp [back,h.not_ge])]

theorem sign_front (h : j ≤ i) : Nerve.sign R (front s i) j = Nerve.sign R s j := by
  have e : pre (front s i) j = pre s j := by
    ext a
    simp only [pre,front,mem_filter]
    exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.le.trans h⟩,g.2⟩⟩
  exact congrArg (fun t : Finset I => (-1:R)^t.card) e

theorem sign_back (h : i ≤ j) :
    Nerve.sign R s i * Nerve.sign R (back s i) j = Nerve.sign R s j := by
  have e : (pre s i).card + (pre (back s i) j).card = (pre s j).card := by
    have hp : (pre s j).filter (· < i) = pre s i := by
      ext a
      simp only [pre,mem_filter]
      exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.trans_le h⟩,g.2⟩⟩
    have hn : (pre s j).filter (fun a => ¬ a < i) = pre (back s i) j := by
      ext a
      simp [pre,back,and_comm,and_left_comm]
    rw [← hp,← hn,card_partition]
  change (-1:R)^(pre s i).card * (-1:R)^(pre (back s i) j).card = _
  rw [← pow_add,e]
  rfl

end
end Commuting.Cup
