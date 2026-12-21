import Commuting.Cup.Signs

/-! Ordered cup product and Stokes identity over a fixed coefficient
module. No factorial is inverted in this construction. -/
namespace Commuting.Cup
open Finset FibreModel Nerve
noncomputable section
variable {I R M N W : Type*} [LinearOrder I] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
    (μ : M →ₗ[R] N →ₗ[R] W) (x : Finset I → M) (y : Finset I → N)
    (s : Finset I) {i : I}

def splitTerm (t u : Finset I) := (-1:R)^t.card • μ (x t) (y u)

theorem expand (hi : i ∈ s) :
    atCut μ (diff R x) y s i + sign R s i • atCut μ x (diff R y) s i =
      jump (splitTerm μ x y) s i +
      ∑ j ∈ s.erase i, sign R s j • atCut μ x y (s.erase j) i := by
  rw [in_front _ _ _ _ hi,in_back _ _ _ _ hi,add_add_add_comm,
    add_cuts s i (fun j => sign R s j • atCut μ x y (s.erase j) i)]
  rw [jump,splitTerm,splitTerm,sign_pivot _ hi,neg_smul,sub_neg_eq_add]
  rfl

theorem stokes (hx : x ∅ = 0) (hy : y ∅ = 0) :
    product μ (diff R x) y s + ∑ i ∈ s, sign R s i • atCut μ x (diff R y) s i =
      diff R (product μ x y) s := by
  unfold product
  rw [← sum_add_distrib]
  have e := sum_congr (s₁ := s) rfl (fun i h => expand μ x y s h)
  rw [e,sum_add_distrib,telescope]
  simp only [splitTerm,hx,hy,map_zero,LinearMap.zero_apply,smul_zero,sub_zero,zero_add]
  rw [swap_sum s (fun i j => sign R s j • atCut μ x y (s.erase j) i)]
  simp only [diff,Finset.smul_sum]

theorem leibniz (p : ℕ) (hx : ∀ t : Finset I, t.card ≠ p+1 → x t = 0) (hy : y ∅ = 0) :
    diff R (product μ x y) s =
      product μ (diff R x) y s + (-1:R)^p • product μ x (diff R y) s := by
  rw [← stokes _ _ _ _ (hx ∅ (by simp)) hy]
  simp only [product,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases hp : (front s i).card = p+1
  · rw [front_card _ hi] at hp
    rw [← Nat.succ.inj hp]
    rfl
  rw [atCut,hx _ hp,map_zero,LinearMap.zero_apply,smul_zero,smul_zero]

end
end Commuting.Cup
