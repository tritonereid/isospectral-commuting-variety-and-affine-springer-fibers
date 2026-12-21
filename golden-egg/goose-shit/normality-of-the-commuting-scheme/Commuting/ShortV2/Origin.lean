import Commuting.ShortV2.Charts
import Commuting.Pointwise.Theorem

/-! The argument on the two regular opens needs no global density theorem.
At the origin only the value of the projected trace formula is used. -/
namespace Commuting.Inner
open Module LieAlgebra Torsor
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra]
attribute [local instance] Paper.viaPullback OrbitData.projectedAlgebra base domain
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

theorem origin_of_trace (t : Xnorm e H →ₗ[Coord e] Coord e) (ht : Detected e H t) :
    Commuting.point e 0 0 (lie_zero _) (t 1) ≠ 0 := by
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  let P := data H
  obtain ⟨a,ha⟩ := Flag.regular_exists H
  have h₀ : P.δ e a ≠ 0 := (Regular.is_regular e a).mpr
    ((Regular.on_cartan (affine k L) (integrates k L) H a).mpr ha)
  obtain ⟨v,hv,_⟩ := ht 1 a a (.inl ha)
  have nz : P.projection e (t v) ≠ 0 := fun h => hv (by rw [h]; rfl)
  have free := Regular.free (affine k L) (integrates k L) H e (fixesCenter k L)
  have chart (b : Bool) : Cover (localized (Regular.atChart e b) (P.weyl e (V H))) ∧
      Function.Surjective (overMap (Regular.atChart e b) (P.normalize e)) := by
    letI := (Regular.normal e b).1
    letI := (Regular.normal e b).2
    refine P.chart_of_trace e (V H) _
      (Paper.restriction e (affine k L) (integrates k L) (fixesCenter k L)) (free b) ?_ t v nz
    intro h
    have he := P.chartValue e b 1 a a
    rw [h,ite_self] at he
    exact h₀ he.symm
  have reads (b : Bool) : P.Reads e (V H) (Regular.atChart e b)
      (t.comp (P.normalize e).toLinearMap) := by
    intro n f h
    rintro ⟨g,x,y⟩ hd
    let φ := P.specializeParam e (g,x,y)
    have he : φ (P.projection e (Regular.atChart e b)) ≠ 0 := hd
    have hn : P.projection e (Regular.atChart e b) ≠ 0 := fun h => he (by rw [h,map_zero])
    obtain ⟨z,hz,hh⟩ := ht g x y (regular_point e H b g x y hd)
    exact Pointwise.nonzero (P.weyl e (V H)) _ (P.normalize e) φ he (fun _ _ => rfl)
      (free b φ he) ((map_ne_zero_iff _ (P.normalize_injective e)).mpr hn)
      (chart b).2 t z hz hh h
  obtain ⟨c,hc⟩ := P.pointwise_formula e (V H) (U H) _ a h₀ (P.chartValue e false)
    (P.chartValue e true) (t.comp (P.normalize e).toLinearMap) unit_group
    (chart false).1 (chart true).1 (reads false) (reads true)
  have hu : IsUnit (P.projection e (t 1)) := by
    have h := hc 1
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one] at h
    change IsUnit (algebraMap (Coord e) (P.imageRing e) (t 1))
    rw [h]
    simp only [map_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have hw : IsUnit (Fintype.card (W H) : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact ((c.isUnit.map _).map _).mul (by simpa using hw.map (algebraMap k (P.imageRing e)))
  have h := (hu.map (P.atParam e (1,0,0))).ne_zero
  change Commuting.point e (P.ad 1 (0:L)) (P.ad 1 (0:L)) (P.commute (1,0,0)) (t 1) ≠ 0 at h
  simpa only [map_zero] using h

end
end Commuting.Inner
