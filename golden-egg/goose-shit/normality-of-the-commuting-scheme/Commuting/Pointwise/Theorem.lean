import Commuting.Pointwise.Input
import Commuting.Pointwise.Scalar

/-! An evaluation criterion for Lemma 3 and the splitting. It is
sufficient to detect each marked point by multiplication against one
class. No uniform choice of the detecting classes is necessary. -/
namespace Commuting.Inner
open Module LieAlgebra Torsor
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra]

attribute [local instance] Paper.viaPullback OrbitData.projectedAlgebra base domain
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2300000

variable (t : Xnorm e H →ₗ[Coord e] Coord e) (ht : Detected e H t)

theorem regular_point (b : Bool) (g : adjoint k L) (x y : H)
    (h : ((data H).projection e (Regular.atChart e b)).val (g,x,y) ≠ 0) :
    Flag.Regular H x ∨ Flag.Regular H y := by
  rw [OrbitData.chartValue] at h
  have aux (a : H) (ha : (data H).δ e a ≠ 0) : Flag.Regular H a :=
    (Regular.on_cartan (affine k L) (integrates k L) H a).mp ((Regular.is_regular e a).mp ha)
  cases b
  · exact .inl (aux _ h)
  · exact .inr (aux _ h)

include ht in
theorem weight_detected [Fintype (W H)] (b : Bool) :
    (data H).Reads e (V H) (Regular.atChart e b)
      (t.comp ((data H).normalize e).toLinearMap) := by
  intro n a p
  rintro ⟨g,x,y⟩ hd
  let P := data H
  let φ := P.specializeParam e (g,x,y)
  have he : φ (P.projection e (Regular.atChart e b)) ≠ 0 := hd
  have hn : P.projection e (Regular.atChart e b) ≠ 0 := fun h => he (by rw [h,map_zero])
  obtain ⟨z,hz,hh⟩ := ht g x y (regular_point e H b g x y hd)
  exact Pointwise.nonzero (P.weyl e (V H)) _ (P.normalize e) φ he (fun _ _ => rfl)
    (Regular.free (affine k L) (integrates k L) H e (fixesCenter k L) b φ he)
    ((map_ne_zero_iff _ (P.normalize_injective e)).mpr hn)
    (Regular.bijective e (affine k L) (integrates k L) H (fixesCenter k L) b).2
    t z hz hh p

include ht in
theorem detected_trace [Fintype (W H)] :
    ∃ c : kˣ, Formula (weyl e H) t (algebraMap k (Coord e) c.val) := by
  let P := data H
  obtain ⟨a,ha⟩ := Flag.regular_exists H
  have h₀ : P.δ e a ≠ 0 := (Regular.is_regular e a).mpr
    ((Regular.on_cartan (affine k L) (integrates k L) H a).mpr ha)
  let D := Regular.cover (affine k L) (integrates k L) H e (fixesCenter k L)
  have hn := P.first_nonzero e _ a h₀ (P.chartValue e false)
  obtain ⟨c,hc⟩ := P.pointwise_formula e (V H) (U H) _ a h₀ (P.chartValue e false)
    (P.chartValue e true) (t.comp (P.normalize e).toLinearMap) unit_group (D false) (D true)
    (weight_detected e H t ht false) (weight_detected e H t ht true)
  refine ⟨c,compare_formula _ ?_ (D false) (torsor e H false)
    (P.normalize e) (P.weyl_base e (V H)) t hc⟩
  exact (map_ne_zero_iff _ (P.normalize_injective e)).mpr hn

include ht in
theorem detected_lemmaThree [Fintype (W H)] :
    ∃ c : kˣ, ∀ b, Torsor.restrict (Regular.atChart e b) t =
      algebraMap (Coord e) (Regular.chart e b) (algebraMap k (Coord e) c.val) •
        (torsor e H b).tr := by
  obtain ⟨c,hc⟩ := detected_trace e H t ht
  exact ⟨c,fun b => local_formula _ (torsor e H b) hc⟩

include ht in
theorem detected_split :
    ∃ p : Xnorm e H →ₗ[Coord e] Coord e, Function.LeftInverse p ((data H).pullback e) := by
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  obtain ⟨c,hc⟩ := detected_trace e H t ht
  have h : IsUnit (t 1) := by
    apply Torsor.unit (k := k) _ hc (c.isUnit.map _)
    intro a ha
    exact (data H).nil_projection e (density e H) a
      ((map_eq_zero_iff _ ((data H).normalize_injective e)).mp ha)
  exact retract_of_value (k := k) (B := Xnorm e H) h ⟨t,rfl⟩

include ht in
theorem theorem_of_detected (cm : CohenMacaulay (Xnorm e H)) :
    Paper.Conclusion e (data H) (V H) := by
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  obtain ⟨p,hp⟩ := detected_split e H t ht
  exact Paper.from_retraction e _ _
    (Paper.restriction e (affine k L) (integrates k L) (fixesCenter k L)) p hp cm

end
end Commuting.Inner
