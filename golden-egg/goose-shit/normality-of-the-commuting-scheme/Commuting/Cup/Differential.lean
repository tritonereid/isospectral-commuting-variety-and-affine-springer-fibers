import Commuting.Cup.Relative
import Commuting.FibreModel.Total

/-! Leibniz formula with variable coefficients. The total-complex
construction will use the same sign function for both directions. -/
namespace Commuting.Cup
open FibreModel Finset
noncomputable section
universe u v w w' w''
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    {P : Nerve.{u,v,w} R I} {Q : Nerve.{u,v,w'} R I} {U : Nerve.{u,v,w''} R I}

theorem sign_nat (R : Type u) [CommRing R] (n : ℕ) :
    Diagram.sign R (n:ℤ) = (-1:R)^n := by
  induction n with
  | zero => simp [Diagram.sign]
  | succ n ih => rw [Nat.cast_succ,Diagram.sign_next,ih,pow_succ,mul_neg_one]

namespace Pair
variable (m : Pair P Q U)

def cup (p q r : ℤ) : P.Cochains (p+1) →ₗ[R] Q.Cochains (q+1) →ₗ[R] U.Cochains (r+1) where
  toFun x := (U.take (r+1)).comp ((m.mul (P.put (p+1) x)).comp (Q.put (q+1)))
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem cup_apply (p q r : ℤ) (x : P.Cochains (p+1)) (y : Q.Cochains (q+1)) :
    m.cup p q r x y = U.take (r+1) (m.mul (P.put _ x) (Q.put _ y)) := rfl

theorem put_cup (p q r : ℤ) (h : p+q=r) (x : P.Cochains (p+1)) (y : Q.Cochains (q+1)) :
    U.put (r+1) (m.cup p q r x y) = m.mul (P.put _ x) (Q.put _ y) := by
  funext s
  by_cases hs : (s.card:ℤ) = r+1
  · rw [cup_apply,U.put_take _ _ hs]
  rw [U.put_off _ _ hs]
  symm
  change m.value _ _ s = _
  apply sum_eq_zero
  intro i hi
  have hj := card_join s hi
  unfold atCut onFace
  by_cases hp : ((front s i).card:ℤ) = p+1
  · rw [face_zero Q _ _ _ (Q.put_off _ _ (by omega)),map_zero]
  rw [face_zero P _ _ _ (P.put_off _ _ hp),map_zero,LinearMap.zero_apply]

variable [Fintype I]

theorem boundary (x : P.Sections) (y : Q.Sections) (p : ℕ)
    (hx : ∀ t : Finset I, t.card ≠ p+1 → x t = 0) (hy : y ∅ = 0) :
    U.boundary (m.mul x y) =
      m.mul (P.boundary x) y + (-1:R)^p • m.mul x (Q.boundary y) := by
  funext s
  have he := face_diff U (m.mul x y) (Subset.refl s)
  rw [onFace,face_self] at he
  have ed : diff R (onFace U (m.mul x y) s) s =
      diff R (product (m.app s) (onFace P x s) (onFace Q y s)) s := by
    apply sum_congr rfl
    intro i _
    rw [m.restriction x y (erase_subset i s)]
  rw [he,ed,leibniz (m.app s) (onFace P x s) (onFace Q y s) s p (fun t ht => face_zero P x s t (hx t ht))
    (face_zero Q y s ∅ hy)]
  change _ = m.value (P.boundary x) y s + (-1:R)^p • m.value x (Q.boundary y) s
  unfold value product
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [atCut,atCut,face_diff P x (show front s i ⊆ s from filter_subset _ _)]
  · congr 1
    apply sum_congr rfl
    intro i _
    rw [atCut,atCut,face_diff Q y (show back s i ⊆ s from filter_subset _ _)]

theorem delta (p q r p' q' r' : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ep : p+1=p') (eq : q+1=q') (er : r+1=r')
    (x : P.Cochains (p+1)) (y : Q.Cochains (q+1)) :
    U.delta (r+1) (r'+1) (m.cup p q r x y) =
      m.cup p' q r' (P.delta (p+1) (p'+1) x) y +
      Diagram.sign R p • m.cup p q' r' x (Q.delta (q+1) (q'+1) y) := by
  have hs : Diagram.sign R p = (-1:R)^p.toNat := by
    simpa only [Int.toNat_of_nonneg hp] using sign_nat R p.toNat
  rw [cup_apply,U.take_delta _ _ (by omega),m.boundary _ _ p.toNat
    (fun t ht => P.put_off _ _ (by omega)) (Q.put_off _ _ (by simp; omega)),
    map_add,map_smul,cup_apply,cup_apply,P.put_delta _ _ (by omega),
    Q.put_delta _ _ (by omega),hs]

end Pair
end
end Commuting.Cup
