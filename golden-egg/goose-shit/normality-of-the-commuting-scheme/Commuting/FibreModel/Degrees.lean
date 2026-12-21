import Commuting.FibreModel.Descent

/-! Separate the cochains by intersection cardinality. Cardinality
zero is the augmentation, cardinality q+1 is Čech degree q. -/
namespace Commuting.FibreModel.Nerve
open Finset
noncomputable section
universe u v w
variable {R : Type u} [CommRing R] {I : Type v} (P : Nerve.{u,v,w} R I)

abbrev Faces (I : Type v) (n : ℤ) := {s : Finset I // (s.card : ℤ) = n}
abbrev Cochains (n : ℤ) := ∀ s : Faces I n, P.M s.val

def put (n : ℤ) : P.Cochains n →ₗ[R] P.Sections where
  toFun x s := if h : (s.card : ℤ) = n then x ⟨s,h⟩ else 0
  map_add' _ _ := funext fun s => by split <;> simp_all
  map_smul' _ _ := funext fun s => by split <;> simp_all

def take (n : ℤ) : P.Sections →ₗ[R] P.Cochains n where
  toFun x s := x s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem take_put (n : ℤ) (x : P.Cochains n) : P.take n (P.put n x) = x := by
  funext s
  exact dif_pos s.property

theorem put_take {n : ℤ} (x : P.Sections) (s : Finset I) (h : (s.card : ℤ) = n) :
    P.put n (P.take n x) s = x s := dif_pos h

theorem put_off {n : ℤ} (x : P.Cochains n) (s : Finset I) (h : (s.card : ℤ) ≠ n) :
    P.put n x s = 0 := dif_neg h

theorem erase_degree [DecidableEq I] {s : Finset I} {i : I} (h : i ∈ s) :
    ((s.erase i).card : ℤ) + 1 = s.card := by
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,card_erase_add_one h]

variable [LinearOrder I] [Fintype I]

def delta (n m : ℤ) : P.Cochains n →ₗ[R] P.Cochains m :=
  (P.take m).comp (P.boundary.comp (P.put n))

theorem delta_apply (n m : ℤ) (x : P.Cochains n) (s : Faces I m) :
    P.delta n m x s = P.boundary (P.put n x) s.val := rfl

theorem take_delta (n m : ℤ) (h : n+1=m) (x : P.Sections) :
    P.delta n m (P.take n x) = P.take m (P.boundary x) := by
  funext s
  change P.boundary (P.put n (P.take n x)) s.val = P.boundary x s.val
  rw [boundary_apply,boundary_apply,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s.val
  · have he := erase_degree hi
    rw [s.property] at he
    rw [part_mem _ _ hi,part_mem _ _ hi,put_take _ _ _ (by omega)]
  rw [part_notMem _ _ hi,part_notMem _ _ hi]

theorem put_delta (n m : ℤ) (h : n+1=m) (x : P.Cochains n) :
    P.put m (P.delta n m x) = P.boundary (P.put n x) := by
  funext s
  by_cases hs : (s.card : ℤ) = m
  · exact P.put_take _ _ hs
  rw [put_off _ _ _ hs,boundary_apply,Finset.sum_apply]
  symm
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · have := erase_degree hi
    rw [part_mem _ _ hi,put_off _ _ _ (by omega),map_zero,smul_zero]
  exact part_notMem _ _ hi

theorem delta_square (n m l : ℤ) (h : n+1=m) (x : P.Cochains n) :
    P.delta m l (P.delta n m x) = 0 := by
  change P.take l (P.boundary (P.put m (P.delta n m x))) = 0
  rw [put_delta _ _ _ h,boundary_square,map_zero]

variable {P}

theorem solve (F : Function.Exact P.boundary P.boundary)
    (n m l : ℤ) (h : n+1=m) (g : m+1=l) (x : P.Cochains m)
    (hx : P.delta m l x = 0) : ∃ y, P.delta n m y = x := by
  have hx' : P.boundary (P.put m x) = 0 := by rw [← put_delta _ _ _ g,hx,map_zero]
  obtain ⟨z,hz⟩ := (F _).mp hx'
  exact ⟨P.take n z,by rw [take_delta _ _ _ h,hz,take_put]⟩

theorem aug_injective (F : Function.Exact P.boundary P.boundary) :
    Function.Injective (P.delta 0 1) := by
  intro x y he
  obtain ⟨z,hz⟩ := solve F (-1) 0 1 (by decide) rfl (x-y) (by rw [map_sub,he,sub_self])
  have hz' : z = 0 := by
    funext s
    have := s.property
    omega
  rw [hz',map_zero] at hz
  exact sub_eq_zero.mp hz.symm

end
end Commuting.FibreModel.Nerve
