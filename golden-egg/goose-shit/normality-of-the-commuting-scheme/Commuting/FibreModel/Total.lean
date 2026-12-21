import Commuting.FibreModel.Diagram

/-! Normalized Čech totalization. The horizontal differential is
the alternating sum of restrictions and the vertical differential
in column q carries the sign (-1)^q. -/
namespace Commuting.FibreModel.Diagram
open CategoryTheory Vanishing
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I] [Fintype I]
    (P : Diagram R I)

def horizontal (i j q r : ℤ) : (P.column q).X i →ₗ[R] (P.column r).X j :=
  if h : 0 ≤ q ∧ q+1=r ∧ i+1=j then
    (P.chart j r (i-q) (by omega) (by omega)).symm.toLinearMap.comp
      (((P.row (i-q)).delta (q+1) (r+1)).comp
        (P.chart i q (i-q) h.1 (by omega)).toLinearMap)
  else 0

theorem chart_horizontal (i j q r t : ℤ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hi : t+q=i) (hj : t+r=j) (h : q+1=r) (x : (P.column q).X i) :
    P.chart j r t hr hj (P.horizontal i j q r x) =
      (P.row t).delta (q+1) (r+1) (P.chart i q t hq hi x) := by
  have e : t = i-q := by omega
  subst t
  rw [horizontal,dif_pos (by exact ⟨hq,h,by omega⟩),LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem square (i j k q r s : ℤ) (hi : i+1=j) (hj : j+1=k)
    (hq : q+1=r) (hr : r+1=s) (x : (P.column q).X i) :
    P.horizontal j k r s (P.horizontal i j q r x) = 0 := by
  by_cases h : 0 ≤ q
  · let t := i-q
    have ht : t+q=i := by dsimp [t]; omega
    apply (P.chart k s t (by omega) (by omega)).injective
    rw [chart_horizontal _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hr,
      chart_horizontal _ _ _ _ _ _ h (by omega) ht (by omega) hq,
      Nerve.delta_square _ _ _ _ (by omega),map_zero]
  haveI := P.outside q (.inl (by omega)) i
  rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero]

theorem anti (i j k q r : ℤ) (hi : i+1=j) (hj : j+1=k) (hq : q+1=r)
    (x : (P.column q).X i) :
    (P.column r).d j k (P.horizontal i j q r x) +
      P.horizontal j k q r ((P.column q).d i j x) = 0 := by
  by_cases h : 0 ≤ q
  · let t := i-q
    have ht : t+q=i := by dsimp [t]; omega
    have ht' : (t+1)+q=j := by omega
    apply (P.chart k r (t+1) (by omega) (by omega)).injective
    rw [map_add,P.chart_vertical j k r t (t+1) (by omega) (by omega) (by omega) hj,
      P.chart_horizontal i j q r t h (by omega) ht (by omega) hq,
      P.chart_horizontal j k q r (t+1) h (by omega) ht' (by omega) hq,
      P.chart_vertical i j q t (t+1) h ht ht' hi,
      Nerve.Map.delta_comm,map_smul,map_zero,← hq,sign_next,neg_smul,neg_add_cancel]
  haveI := P.outside q (.inl (by omega)) i
  rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero,map_zero,map_zero,add_zero]

def double : Double R where
  col := P.column
  h := P.horizontal
  square := P.square
  anti := P.anti

theorem finite : P.double.FiniteCover (Fintype.card I) := P.outside

abbrev total := P.double.total

end
end Commuting.FibreModel.Diagram
