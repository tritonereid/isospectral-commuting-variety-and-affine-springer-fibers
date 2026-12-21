import Commuting.WeightV2.Extract

/-! An integral extension in a common fraction field inherits a positive
bigrading. A common denominator works for every power, ruling out
negative weights, including for a non-standard multigrading. -/
namespace Commuting.WeightV2
open Submodule
noncomputable section
variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (S : Tor k → B ≃ₐ[k] B)

abbrev lin (g : Tor k) := (S g).toLinearMap
abbrev W := eig (lin S)

theorem mem_W (i : Index) (x : B) :
    x ∈ W S i ↔ ∀ g : Tor k, S g x = eigenvalue g.1 g.2 i • x := Iff.rfl

theorem weight_mul {i j : Index} {x y : B} (hx : x ∈ W S i) (hy : y ∈ W S j) :
    x*y ∈ W S (i+j) := by
  rw [mem_W] at hx hy ⊢
  intro g
  rw [map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [eigenvalue,Prod.fst_add,Prod.snd_add,pow_add]
  congr 1
  ac_rfl

theorem weight_one : (1 : B) ∈ W S 0 := by
  rw [mem_W]
  simp [eigenvalue]

theorem weight_pow {i : Index} {x : B} (hx : x ∈ W S i) (n : ℕ) :
    x^n ∈ W S (n • i) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact weight_one S
  | succ n ih => rw [pow_succ,succ_nsmul]; exact weight_mul S ih hx

theorem parts_mul {x y : B} (hx : x ∈ parts (lin S)) (hy : y ∈ parts (lin S)) :
    x*y ∈ parts (lin S) := by
  obtain ⟨s,f,hf,rfl⟩ := decomposition _ x hx
  obtain ⟨t,g,hg,rfl⟩ := decomposition _ y hy
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.mul_sum]
  exact Submodule.sum_mem _ fun j _ => (le_iSup (W S) (i+j)) (weight_mul S (hf i) (hg j))

theorem eigenvalue_ne (g : Tor k) (i : Index) : eigenvalue g.1 g.2 i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ g.1.ne_zero) (pow_ne_zero _ g.2.ne_zero)

variable [CharZero k] [IsDomain B]

omit [IsDomain B] in
theorem character_unique {i j : Index} {x : B} (hx : x ≠ 0)
    (hi : x ∈ W S i) (hj : x ∈ W S j) : i = j := by
  apply separate (k := k)
  intro u v
  apply smul_left_injective k hx
  exact ((mem_W S i _).mp hi (u,v)).symm.trans ((mem_W S j _).mp hj (u,v))

theorem character_of_product {i j : Index} {p x : B} (hp : p ∈ W S i) (hp' : p ≠ 0)
    (hpx : p*x ∈ W S j) (hx : x ∈ parts (lin S)) (hne : x ≠ 0) :
    ∃ l : Index, i+l=j := by
  have st : ∀ g y, y ∈ Submodule.span k ({x} : Set B) → lin S g y ∈ Submodule.span k ({x} : Set B) := by
    intro g y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    rw [map_smul]
    apply Submodule.smul_mem
    apply mem_span_singleton.mpr
    let a := eigenvalue g.1 g.2 i
    let b := eigenvalue g.1 g.2 j
    refine ⟨a⁻¹*b,?_⟩
    have he := (mem_W S j _).mp hpx g
    rw [map_mul,(mem_W S i _).mp hp g,smul_mul_assoc] at he
    apply mul_left_cancel₀ hp'
    change p * ((a⁻¹*b) • x) = p * S g x
    rw [mul_smul_comm,← smul_smul,show b • (p*x) = _ from he.symm,smul_smul,
      inv_mul_cancel₀ (eigenvalue_ne g i),one_smul]
  obtain ⟨l,y,hy,hy',ny⟩ := exists_eigen (lin S) _ st hx (mem_span_singleton_self x) hne
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy'
  refine ⟨l,character_unique S (mul_ne_zero hp' ny) (weight_mul S hp hy) ?_⟩
  rw [mul_smul_comm]
  exact (W S j).smul_mem _ hpx

theorem positive {i j : Index} {p x : B} (hp : p ∈ W S i) (hp' : p ≠ 0)
    (hpx : p*x ∈ W S j) (hx : ∀ n : ℕ, p*x^n ∈ parts (lin S)) (hne : x ≠ 0) :
    i ≤ j := by
  have bound (n : ℕ) : n • i ≤ i+n • j := by
    have he : p^n * (p*x^n) ∈ W S (i+n • j) := by
      rw [show p^n * (p*x^n) = p * (p*x)^n by rw [mul_pow]; ac_rfl]
      exact weight_mul S hp (weight_pow S hpx n)
    obtain ⟨l,hl⟩ := character_of_product S (weight_pow S hp n) (pow_ne_zero _ hp') he (hx n)
      (mul_ne_zero hp' (pow_ne_zero _ hne))
    rw [← hl]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  have test (a b : ℕ) (h : ∀ n : ℕ, n*a ≤ a+n*b) : a ≤ b := by
    by_contra! hlt
    have h' := Nat.mul_le_mul_left (a+1) (show b+1 ≤ a by omega)
    rw [Nat.mul_add,mul_one] at h'
    have := h (a+1)
    omega
  exact ⟨test _ _ (fun n => by simpa using (bound n).1),
    test _ _ (fun n => by simpa using (bound n).2)⟩

end
end Commuting.WeightV2
