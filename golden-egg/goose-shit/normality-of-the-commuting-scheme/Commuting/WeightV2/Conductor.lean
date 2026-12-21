import Commuting.WeightV2.Saturation

/-! Extract a homogeneous conductor element and use it to transfer
the nonnegative torus grading along a finite birational inclusion. -/
namespace Commuting.WeightV2
open Submodule
noncomputable section
variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (S : Tor k → B ≃ₐ[k] B)

def conduct (V : Submodule k B) : Submodule k B where
  carrier := { d | ∀ x, d*x ∈ V }
  zero_mem' x := by rw [zero_mul]; exact V.zero_mem
  add_mem' := by
    intro a b ha hb x
    rw [add_mul]
    exact V.add_mem (ha x) (hb x)
  smul_mem' := by
    intro c a ha x
    rw [smul_mul_assoc]
    exact V.smul_mem _ (ha x)

variable [IsDomain B] [CharZero k] (V : Submodule k B)
    (stable : ∀ g x, x ∈ V → S g x ∈ V) (graded : V ≤ parts (lin S))

include stable graded in
omit [IsDomain B] in
theorem homogeneous_denominator (cond : ∃ d, d ∈ conduct V ∧ d ≠ 0) :
    ∃ i p, p ∈ W S i ∧ p ∈ conduct V ∧ p ≠ 0 := by
  have st : ∀ g x, x ∈ conduct V → lin S g x ∈ conduct V := by
    intro g x hx y
    change S g x * y ∈ V
    have he := stable g _ (hx ((S g).symm y))
    rw [map_mul,AlgEquiv.apply_symm_apply] at he
    exact he
  obtain ⟨d,hd,hn⟩ := cond
  have he := hd 1
  rw [mul_one] at he
  exact exists_eigen _ _ st (graded he) hd hn

theorem weight_of_divisor {i j : Index} {p x : B}
    (hp : p ∈ W S i) (he : p ≠ 0)
    (hpx : p*x ∈ W S j) (hx : ∀ n : ℕ, p*x^n ∈ parts (lin S)) (hne : x ≠ 0) :
    x ∈ W S (j-i) := by
  have hle := positive S hp he hpx hx hne
  have hij : j = i+(j-i) := Prod.ext (Nat.add_sub_of_le hle.1).symm (Nat.add_sub_of_le hle.2).symm
  rw [mem_W] at hp hpx ⊢
  intro g
  have hs : eigenvalue g.1 g.2 i * eigenvalue g.1 g.2 (j-i) = eigenvalue g.1 g.2 j := by
    conv_rhs => rw [hij]
    simp only [eigenvalue,Prod.fst_add,Prod.snd_add,pow_add]
    ac_rfl
  apply mul_left_cancel₀ ((map_ne_zero_iff _ (S g).injective).mpr he)
  rw [← map_mul,hpx g,hp g,smul_mul_assoc,mul_smul_comm,smul_smul,hs]

include graded in
theorem all_parts {i : Index} {p : B} (hp : p ∈ W S i) (he : p ≠ 0)
    (hc : p ∈ conduct V) (x : B) : x ∈ parts (lin S) := by
  have st : ∀ g y, y ∈ LinearMap.range (LinearMap.mul k B p) →
      lin S g y ∈ LinearMap.range (LinearMap.mul k B p) := by
    rintro g _ ⟨y,rfl⟩
    refine ⟨eigenvalue g.1 g.2 i • S g y,?_⟩
    change p * _ = S g (p*y)
    rw [map_mul,(mem_W S i p).mp hp g,mul_smul_comm,smul_mul_assoc]
  obtain ⟨s,f,hf,hm,h⟩ := decompose_mem _ _ st (p*x) (graded (hc x)) ⟨x,rfl⟩
  choose! y hy using (show ∀ j ∈ s, ∃ y, p*y = f j from fun j hj => hm j hj)
  have hx : ∑ j ∈ s, y j = x := by
    apply mul_left_cancel₀ he
    rw [Finset.mul_sum,← h]
    exact Finset.sum_congr rfl hy
  rw [← hx]
  apply Submodule.sum_mem
  intro j hj
  by_cases hz : y j = 0
  · rw [hz]; exact zero_mem _
  refine (le_iSup (eig (lin S)) (j-i)) (weight_of_divisor S hp he ?_
    (fun n => graded (hc _)) hz)
  rw [hy _ hj]
  exact hf j

include stable graded in
theorem saturation (cond : ∃ d, d ∈ conduct V ∧ d ≠ 0) :
    Submodule.span k {x : B | ∃ i, x ∈ W S i} = ⊤ := by
  obtain ⟨i,p,hp,hc,he⟩ := homogeneous_denominator S V stable graded cond
  apply eq_top_iff.mpr
  have h : parts (lin S) ≤ Submodule.span k {x : B | ∃ i, x ∈ W S i} :=
    iSup_le (fun i _ hx => Submodule.subset_span ⟨i,hx⟩)
  exact fun x _ => h (all_parts S V graded hp he hc x)

end
end Commuting.WeightV2
