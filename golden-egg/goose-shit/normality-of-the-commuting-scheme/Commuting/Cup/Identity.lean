import Commuting.Cup.Total

/-! Units at the level of complexes and on the totalization. A
two-sided unit is automatically closed by the Leibniz formula. -/
namespace Commuting.Cup
open FibreModel Diagram
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I] [Fintype I]

structure UnitPair (P : Koszul.Complex R) extends Pairing P P P where
  unit : P.X 0
  left : ∀ (i : ℤ) x, app 0 i i (zero_add _) unit x = x
  right : ∀ (i : ℤ) x, app i 0 i (add_zero _) x unit = x

theorem UnitPair.closed {P : Koszul.Complex R} (m : UnitPair P) : P.d 0 1 m.unit = 0 := by
  have h := m.rule 0 0 0 1 1 1 rfl rfl rfl rfl m.unit m.unit
  rw [m.left,m.right,m.left,sign_zero,one_smul] at h
  exact (add_eq_left.mp h.symm)

structure Unital (P : Diagram R I) extends Spatial P P P where
  unit : (P.row 0).Sections
  compatible : Compatible (P.row 0) unit
  left : ∀ i s, s.Nonempty → ∀ y, (app 0 i i (zero_add _)).app s (unit s) y = y
  right : ∀ i s, s.Nonempty → ∀ y, (app i 0 i (add_zero _)).app s y (unit s) = y

namespace Unital
variable {P : Diagram R I} (m : Unital P)

def colUnit : (P.column 0).X 0 :=
  (P.chart 0 0 0 le_rfl rfl).symm ((P.row 0).take 1 m.unit)

theorem left_cell (i q : ℤ) (hq : 0 ≤ q) (x : (P.column q).X i) :
    m.cell 0 i i 0 q q (zero_add _) (zero_add _) m.colUnit x = x := by
  apply (P.chart i q (i-q) hq (by omega)).injective
  rw [m.chart_cell 0 i i 0 q q 0 (i-q) (i-q) _ _ le_rfl hq hq rfl (by omega) (by omega),
    colUnit,LinearEquiv.apply_symm_apply,zero_mul,sign_zero,one_smul,
    Cup.left _ m.unit m.compatible (m.left _) _ hq]

theorem right_cell (i q : ℤ) (hq : 0 ≤ q) (x : (P.column q).X i) :
    m.cell i 0 i q 0 q (add_zero _) (add_zero _) x m.colUnit = x := by
  apply (P.chart i q (i-q) hq (by omega)).injective
  rw [m.chart_cell i 0 i q 0 q (i-q) 0 (i-q) _ _ hq le_rfl hq (by omega) rfl (by omega),
    colUnit,LinearEquiv.apply_symm_apply,mul_zero,sign_zero,one_smul,
    Cup.right _ m.unit m.compatible (m.right _) _ hq]

theorem total_left (i : ℤ) (x : Terms P i) :
    m.totalMap 0 i i (zero_add _) (single P 0 0 m.colUnit) x = x := by
  induction x using induction_terms P with
  | zero => exact map_zero _
  | one q hq x => rw [m.total_single _ _ _ _ _ q _ (zero_add _),m.left_cell _ _ hq]
  | add _ _ ha hb => rw [map_add,ha,hb]

theorem total_right (i : ℤ) (x : Terms P i) :
    m.totalMap i 0 i (add_zero _) x (single P 0 0 m.colUnit) = x := by
  induction x using induction_terms P with
  | zero => rw [map_zero,LinearMap.zero_apply]
  | one q hq x => rw [m.total_single _ _ _ _ _ q _ (add_zero _),m.right_cell _ _ hq]
  | add _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb]

def total : UnitPair P.total where
  toPairing := m.toSpatial.total
  unit := single P 0 0 m.colUnit
  left := m.total_left
  right := m.total_right

end Unital
end
end Commuting.Cup
