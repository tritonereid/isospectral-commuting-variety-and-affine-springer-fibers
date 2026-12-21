import Commuting.Cup.Columns

/-! The Čech multiplication for complexes of modules, with the
Koszul sign from switching the two inner degrees. -/
namespace Commuting.Cup
open FibreModel Diagram
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I] [Fintype I]

structure Pairing (P Q U : Koszul.Complex R) where
  app : ∀ i j k : ℤ, i+j=k → P.X i →ₗ[R] Q.X j →ₗ[R] U.X k
  rule : ∀ i j k i' j' k' : ℤ, ∀ (e : i+j=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    x y, U.d k k' (app i j k e x y) =
      app i' j k' (by omega) (P.d i i' x) y +
      sign R i • app i j' k' (by omega) x (Q.d j j' y)

namespace Spatial
variable {P Q U : Diagram R I} (m : Spatial P Q U)
set_option maxHeartbeats 1500000

theorem total_rule (i j k i' j' k' : ℤ) (e : i+j=k)
    (hi : i+1=i') (hj : j+1=j') (hk : k+1=k') (x : Terms P i) (y : Terms Q j) :
    U.double.diff k k' (m.totalMap i j k e x y) =
      m.totalMap i' j k' (by omega) (P.double.diff i i' x) y +
      sign R i • m.totalMap i j' k' (by omega) x (Q.double.diff j j' y) := by
  induction x using induction_terms P with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb,smul_add]
    abel
  | one q hq x =>
    induction y using induction_terms Q with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add,ha,hb,smul_add]
      abel
    | one r hr y =>
      let s := q+r
      have g : q+r=s := rfl
      rw [m.total_single _ _ _ _ _ s _ g,
        diff_single U k k' s (s+1) rfl,diff_single P i i' q (q+1) rfl,
        diff_single Q j j' r (r+1) rfl,map_add,LinearMap.add_apply,map_add,
        m.total_single _ _ _ q r s _ g,
        m.total_single _ _ _ (q+1) r (s+1) _ (by omega),
        m.total_single _ _ _ q r s _ g,
        m.total_single _ _ _ q (r+1) (s+1) _ (by omega),
        m.cell_vertical i j k i' j' k' q r s e hi hj hk g hq hr,
        m.cell_horizontal i j k i' j' k' q r s (q+1) (r+1) (s+1)
          e hi hj hk g hq hr rfl rfl rfl]
      simp only [map_add,map_smul,smul_add]
      abel

def total : Pairing P.total Q.total U.total where
  app := m.totalMap
  rule i j k i' j' k' e hi hj hk x y := by
    rw [P.double.total_d i i' hi,Q.double.total_d j j' hj,U.double.total_d k k' hk]
    exact m.total_rule i j k i' j' k' e hi hj hk x y

end Spatial
end
end Commuting.Cup
