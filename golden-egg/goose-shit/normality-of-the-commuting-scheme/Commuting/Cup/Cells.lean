import Commuting.Cup.Spatial

/-! The two signed Leibniz identities for a pair of homogeneous
components of a normalized total complex. -/
namespace Commuting.Cup.Spatial
open FibreModel Diagram
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I] [Fintype I]
    {P Q U : Diagram R I} (m : Spatial P Q U)

theorem vertical_sign (R : Type u) [CommRing R] (a r q : ℤ) :
    sign R (q+r) * sign R (a*r) = sign R ((a+1)*r) * sign R q ∧
    sign R (q+r) * (sign R (a*r) * sign R a) =
      sign R (a+q) * (sign R (a*r) * sign R r) := by
  rw [add_mul,one_mul,sign_add,sign_add,sign_add]
  constructor <;> ac_rfl

theorem horizontal_sign (R : Type u) [CommRing R] (a r q : ℤ) :
    sign R (a*r) * sign R q = sign R (a+q) * sign R (a*(r+1)) := by
  rw [mul_add,mul_one,sign_add,sign_add]
  calc
    _ = (sign R a * sign R a) * (sign R (a*r) * sign R q) := by rw [sign_sq,one_mul]
    _ = _ := by ac_rfl

set_option maxHeartbeats 950000

theorem cell_vertical (i j k i' j' k' q r s : ℤ)
    (e : i+j=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (g : q+r=s) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (x : (P.column q).X i) (y : (Q.column r).X j) :
    (U.column s).d k k' (m.cell i j k q r s e g x y) =
      m.cell i' j k' q r s (by omega) g ((P.column q).d i i' x) y +
      sign R i • m.cell i j' k' q r s (by omega) g x ((Q.column r).d j j' y) := by
  let a := i-q
  let b := j-r
  let c := k-s
  have ha : a+q=i := by dsimp [a]; omega
  have hb : b+r=j := by dsimp [b]; omega
  have hc : c+s=k := by dsimp [c]; omega
  have hs : 0 ≤ s := by omega
  apply (U.chart k' s (c+1) hs (by omega)).injective
  rw [U.chart_vertical _ _ _ c _ hs hc _ hk,
    m.chart_cell _ _ _ _ _ _ a b c e g hq hr hs ha hb hc,map_smul,
    derivation _ _ _ _ _ _ _ (m.rule a b c (a+1) (b+1) (c+1) (by omega) rfl rfl rfl),
    map_add, map_smul (U.chart _ _ _ _ _),
    m.chart_cell _ _ _ _ _ _ (a+1) b (c+1) _ g hq hr hs (by omega) hb (by omega),
    m.chart_cell _ _ _ _ _ _ a (b+1) (c+1) _ g hq hr hs ha (by omega) (by omega),
    P.chart_vertical i i' q a (a+1) hq ha (by omega) hi,
    Q.chart_vertical j j' r b (b+1) hr hb (by omega) hj]
  simp only [map_smul,LinearMap.smul_apply,smul_add]
  have h := vertical_sign R a r q
  rw [g,ha] at h
  rw [smul_smul (sign R s) (sign R (a*r)),h.1,← smul_smul,
    smul_smul (sign R (a*r)) (sign R a),smul_smul (sign R s),h.2,← smul_smul,← smul_smul]

theorem cell_horizontal (i j k i' j' k' q r s q' r' s' : ℤ)
    (e : i+j=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (g : q+r=s) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (eq : q+1=q') (er : r+1=r') (es : s+1=s')
    (x : (P.column q).X i) (y : (Q.column r).X j) :
    U.horizontal k k' s s' (m.cell i j k q r s e g x y) =
      m.cell i' j k' q' r s' (by omega) (by omega) (P.horizontal i i' q q' x) y +
      sign R i • m.cell i j' k' q r' s' (by omega) (by omega) x (Q.horizontal j j' r r' y) := by
  let a := i-q
  let b := j-r
  let c := k-s
  have ha : a+q=i := by dsimp [a]; omega
  have hb : b+r=j := by dsimp [b]; omega
  have hc : c+s=k := by dsimp [c]; omega
  have hs : 0 ≤ s := by omega
  apply (U.chart k' s' c (by omega) (by omega)).injective
  rw [U.chart_horizontal _ _ _ _ c hs (by omega) hc (by omega) es,
    m.chart_cell _ _ _ _ _ _ a b c e g hq hr hs ha hb hc,map_smul,
    Pair.delta _ _ _ _ q' r' s' hq hr eq er es,
    map_add, map_smul (U.chart _ _ _ _ _),
    m.chart_cell _ _ _ _ _ _ a b c _ _ (by omega) hr (by omega) (by omega) hb (by omega),
    m.chart_cell _ _ _ _ _ _ a b c _ _ hq (by omega) (by omega) ha (by omega) (by omega),
    P.chart_horizontal i i' q q' a hq (by omega) ha (by omega) eq,
    Q.chart_horizontal j j' r r' b hr (by omega) hb (by omega) er]
  have h := horizontal_sign R a r q
  rw [ha,er] at h
  rw [smul_add,smul_smul (sign R (a*r)) (sign R q),h,← smul_smul]

end
end Commuting.Cup.Spatial
