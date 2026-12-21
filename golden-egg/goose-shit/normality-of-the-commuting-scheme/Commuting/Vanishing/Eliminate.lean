import Commuting.Vanishing.Double

/-! Eliminate a cocycle one Čech column at a time. This realizes
the vanishing part of the spectral sequence of the finite cover
directly at the cochain level. -/
namespace Commuting.Vanishing.Double
open CategoryTheory
noncomputable section
universe u
variable {R : Type u} [CommRing R] (D : Double R)

/-- The leading component of a total cycle is the sum of a horizontal
coboundary of a vertical cycle and a vertical coboundary. -/
def Eliminate (i q : ℤ) := ∀ x ∈ Z (D.col q) i,
    D.h i (i+1) q (q+1) x ∈ B (D.col (q+1)) (i+1) →
    ∃ a : Z (D.col (q-1)) (i-1), ∃ b : (D.col q).X (i-1),
      (D.col q).d (i-1) i b + D.h (i-1) i (q-1) q a.val = x

def twoColumns (i q : ℤ) (a : (D.col (q-1)).X i) (b : (D.col q).X i) : D.group i :=
  Pi.single (q-1) a + Pi.single q b

theorem column_before (i q : ℤ) (a : (D.col (q-1)).X i) (b : (D.col q).X i)
    {r : ℤ} (hr : r < q-1) : D.twoColumns i q a b r = 0 := by
  simp only [twoColumns,Pi.add_apply,Pi.single_eq_of_ne (show r ≠ q-1 by omega),
    Pi.single_eq_of_ne (show r ≠ q by omega),zero_add]

theorem column_prev (i q : ℤ) (a : (D.col (q-1)).X i) (b : (D.col q).X i) :
    D.twoColumns i q a b (q-1) = a := by
  simp only [twoColumns,Pi.add_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne (show q-1 ≠ q by omega),add_zero]

theorem column_self (i q : ℤ) (a : (D.col (q-1)).X i) (b : (D.col q).X i) :
    D.twoColumns i q a b q = b := by
  simp only [twoColumns,Pi.add_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne (show q ≠ q-1 by omega),zero_add]

theorem lead {i q : ℤ} (x : D.group i) (hx : D.diff i (i+1) x = 0)
    (h : ∀ r < q, x r = 0) : x q ∈ Z (D.col q) i := by
  have he := congrFun hx q
  rw [diff_apply,h (q-1) (by omega),map_zero,add_zero] at he
  exact he

theorem horizontal {i : ℤ} (q : ℤ) (x : D.group i) (hx : D.diff i (i+1) x = 0) :
    D.h i (i+1) q (q+1) (x q) ∈ B (D.col (q+1)) (i+1) := by
  have he := congrFun hx (q+1)
  change _ = (0 : (D.col (q+1)).X (i+1)) at he
  rw [diff_apply,add_sub_cancel_right] at he
  have hh : ∀ j : ℤ, j = i → ∃ y, (D.col (q+1)).d j (i+1) y =
      D.h i (i+1) q (q+1) (x q) := by
    rintro j rfl
    exact ⟨-(x (q+1)),(map_neg _ _).trans (neg_eq_of_add_eq_zero_right he)⟩
  exact hh (i+1-1) (by omega)

theorem raise {i q : ℤ} (e : D.Eliminate i q) (x : D.group i)
    (hx : D.diff i (i+1) x = 0) (h : ∀ r < q, x r = 0) :
    ∃ y : D.group (i-1), ∀ r < q+1, D.diff (i-1) i y r = x r := by
  obtain ⟨a,b,he⟩ := e _ (D.lead x hx h) (D.horizontal q x hx)
  refine ⟨D.twoColumns (i-1) q a.val b,?_⟩
  intro r hr
  rw [diff_apply]
  rcases eq_or_lt_of_le (show r ≤ q by omega) with rfl|h'
  · rw [column_self,column_prev]
    exact he
  rw [h r h',column_before _ _ _ _ _ (show r-1 < q-1 by omega),map_zero,add_zero]
  rcases eq_or_lt_of_le (show r ≤ q-1 by omega) with rfl|h''
  · rw [column_prev]
    have hz : ∀ j : ℤ, i-1+1 = j → (D.col (q-1)).d (i-1) j a.val = 0 := by
      rintro j rfl
      exact a.property
    exact hz _ (by omega)
  · rw [column_before _ _ _ _ _ h'',map_zero]

theorem solve (b : ℤ) (hb : D.FiniteCover b) (i : ℤ)
    (e : ∀ q, D.Eliminate i q) (x : D.group i) (hx : D.diff i (i+1) x = 0) :
    ∃ y : D.group (i-1), D.diff (i-1) i y = x := by
  suffices aux : ∀ n : ℕ, ∃ y : D.group (i-1), ∀ r : ℤ, r < n → D.diff (i-1) i y r = x r by
    obtain ⟨y,hy⟩ := aux b.toNat
    refine ⟨y,funext fun r => ?_⟩
    by_cases h : r < b
    · exact hy r (by omega)
    letI := hb r (Or.inr (not_lt.mp h)) i
    exact Subsingleton.elim _ _
  intro n
  induction n with
  | zero =>
    refine ⟨0,fun r hr => ?_⟩
    letI := hb r (Or.inl (by omega)) i
    exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    let z := x - D.diff (i-1) i y
    have hz : D.diff i (i+1) z = 0 := by
      rw [show z = _ from rfl,map_sub,hx,D.diff_diff _ _ _ (by omega) rfl,sub_zero]
    obtain ⟨t,ht⟩ := D.raise (e n) z hz (fun r hr => sub_eq_zero.mpr (hy r hr).symm)
    refine ⟨y+t,?_⟩
    intro r hr
    rw [map_add,Pi.add_apply,ht r (by omega)]
    exact add_sub_cancel _ _

theorem positive (b : ℤ) (hb : D.FiniteCover b)
    (e : ∀ i : ℤ, 0 < i → ∀ q, D.Eliminate i q) : Positive D.total := by
  intro i hi
  exact (D.exact_total (i-1) i (i+1) (by omega) rfl).mpr (D.solve b hb i (e i hi))

end
end Commuting.Vanishing.Double
