import Commuting.Cup.Cells
import Mathlib.Data.Int.Interval

/-! Decomposition into single columns and finite convolution.
All sums in the total pairings run through the finite Čech interval. -/
namespace Commuting.Cup
open FibreModel Diagram Finset
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [Fintype I]
    (P : Diagram R I)

abbrev Terms (i : ℤ) := ∀ q : ℤ, (P.column q).X i

def single (i q : ℤ) : (P.column q).X i →ₗ[R] Terms P i := LinearMap.single R (fun r => (P.column r).X i) q

@[simp] theorem single_same (i q : ℤ) (x : (P.column q).X i) : single P i q x q = x :=
  by rw [single,LinearMap.single_apply,Pi.single_eq_same]

theorem single_other (i : ℤ) {q r : ℤ} (x : (P.column q).X i) (h : r ≠ q) :
    single P i q x r = 0 := by rw [single,LinearMap.single_apply,Pi.single_eq_of_ne h]

def cols (I : Type v) [Fintype I] : Finset ℤ := Ico 0 (Fintype.card I : ℤ)

theorem off (i q : ℤ) (x : (P.column q).X i) (h : q ∉ cols I) : x = 0 := by
  rw [cols,mem_Ico] at h
  haveI := P.outside q (by omega) i
  exact Subsingleton.elim _ _

theorem expand_terms (i : ℤ) (x : Terms P i) : ∑ q ∈ cols I, single P i q (x q) = x := by
  funext r
  rw [sum_apply,sum_eq_single r]
  · rw [single_same]
  · intro q _ h
    exact single_other P i _ h.symm
  intro hr
  rw [single_same,off P i r (x r) hr]

theorem induction_terms {i : ℤ} (x : Terms P i) {motive : Terms P i → Prop}
    (zero : motive 0) (one : ∀ q, 0 ≤ q → ∀ u, motive (single P i q u))
    (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  rw [← expand_terms P i x]
  exact sum_induction _ _ add zero
    fun q h => one q (mem_Ico.mp h).1 _

variable [LinearOrder I]

theorem diff_single (i j q r : ℤ) (e : q+1=r) (x : (P.column q).X i) :
    P.double.diff i j (single P i q x) =
      single P j q ((P.column q).d i j x) + single P j r (P.horizontal i j q r x) := by
  funext s
  change (P.column s).d i j (single P i q x s) +
    P.horizontal i j (s-1) s (single P i q x (s-1)) = _
  rw [Pi.add_apply]
  congr 1
  · by_cases h : s = q
    · subst s; rw [single_same,single_same]
    rw [single_other _ _ _ h,single_other _ _ _ h,map_zero]
  by_cases h : s = r
  · subst s
    rw [show r-1=q by omega,single_same,single_same]
  rw [single_other P i _ (show s-1 ≠ q by omega),single_other P j _ h,map_zero]

namespace Spatial
variable {P} {Q U : Diagram R I} (m : Spatial P Q U)

def totalMap (i j k : ℤ) (e : i+j=k) : Terms P i →ₗ[R] Terms Q j →ₗ[R] Terms U k :=
  ∑ q ∈ cols I, ∑ r ∈ cols I,
    ((m.cell i j k q r (q+r) e rfl).compl₁₂ (LinearMap.proj q) (LinearMap.proj r)).compr₂
      (single U k (q+r))

theorem total_apply (i j k : ℤ) (e : i+j=k) (x : Terms P i) (y : Terms Q j) :
    m.totalMap i j k e x y = ∑ q ∈ cols I, ∑ r ∈ cols I,
      single U k (q+r) (m.cell i j k q r (q+r) e rfl (x q) (y r)) := by
  simp only [totalMap,LinearMap.sum_apply,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,
    LinearMap.proj_apply]

theorem total_single (i j k q r s : ℤ) (e : i+j=k) (g : q+r=s)
    (x : (P.column q).X i) (y : (Q.column r).X j) :
    m.totalMap i j k e (single P i q x) (single Q j r y) =
      single U k s (m.cell i j k q r s e g x y) := by
  subst s
  by_cases hq : q ∈ cols I
  · by_cases hr : r ∈ cols I
    · rw [total_apply,sum_eq_single_of_mem q hq]
      · rw [sum_eq_single_of_mem r hr]
        · rw [single_same,single_same]
        intro t _ ht
        rw [single_other _ _ _ ht,map_zero,map_zero]
      intro t _ ht
      apply sum_eq_zero
      intro p _
      rw [single_other _ _ _ ht,map_zero,LinearMap.zero_apply,map_zero]
    simp only [off Q j r y hr,map_zero]
  simp only [off P i q x hq,map_zero,LinearMap.zero_apply]

end Spatial
end
end Commuting.Cup
