import Commuting.LemmaThree.Chart

/-! A two-chart reduction of the proposition and theorem of the short
paper. No equivariance, fibre labelling, or prescribed values of t are
assumed. Perfectness is a condition on the localized multiplication
pairing. The general existence of this t remains a geometric question. -/
namespace Commuting.Inner
open Module LieAlgebra Flag Torsor
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) (H : LieSubalgebra k L) [H.IsCartanSubalgebra]

attribute [local instance] Paper.viaPullback OrbitData.projectedAlgebra base
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2600000

abbrev V := Regular.action H (Ad k L)
abbrev U := (affine k L).action (Reductive.diagonal H)
theorem domain : IsDomain ((data H).imageRing e) := (data H).image_domain e (U H)
attribute [local instance] domain
abbrev weyl := Paper.weyl e (data H) (V H)

variable [DecidableEq ι] (t : Xnorm e H →ₗ[Coord e] Coord e)
def Perfect : Prop := ∀ b, PerfectAt (Regular.atChart e b) t

theorem torsor (b : Bool) : Cover (localized (Regular.atChart e b) (weyl e H)) :=
  Regular.norm_cover (affine k L) (integrates k L) H e (fixesCenter k L) b

theorem scalar [Fintype (W H)] (ht : Perfect e H t) :
    ∃ c : kˣ, Formula (weyl e H) t (algebraMap k (Coord e) c.val) := by
  have reg : ∃ a : (data H).t, LieAlgebra.IsRegular k (a:L) := by
    obtain ⟨a,ha⟩ := regular_exists H
    exact ⟨a,(Regular.on_cartan (affine k L) (integrates k L) H a).mpr ha⟩
  exact (data H).normFormula e (V H) (U H) unit_group reg
    (Regular.cover (affine k L) (integrates k L) H e (fixesCenter k L)) t ht (torsor e H)

/-- The same nonzero scalar works on both principal opens, as an
equality of module homomorphisms over their coordinate rings. -/
theorem lemmaThree [Fintype (W H)] (ht : Perfect e H t) :
    ∃ c : kˣ, ∀ b, Torsor.restrict (Regular.atChart e b) t =
      algebraMap (Coord e) (Regular.chart e b) (algebraMap k (Coord e) c.val) •
        (torsor e H b).tr := by
  obtain ⟨c,hc⟩ := scalar e H t ht
  exact ⟨c,fun b => local_formula _ (torsor e H b) hc⟩

theorem unit_value (ht : Perfect e H t) : IsUnit (t 1) := by
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  obtain ⟨c,hc⟩ := scalar e H t ht
  apply Torsor.unit (k := k) _ hc (c.isUnit.map _)
  intro a ha
  exact (data H).nil_projection e (density e H) a
    ((map_eq_zero_iff _ ((data H).normalize_injective e)).mp ha)

theorem proposition (ht : Perfect e H t) :
    ∃ p : Xnorm e H →ₗ[Coord e] Coord e, Function.LeftInverse p ((data H).pullback e) :=
  retract_of_value (k := k) (B := Xnorm e H) (unit_value e H t ht) ⟨t,rfl⟩

theorem theorem_of_perfect (ht : Perfect e H t) (cm : CohenMacaulay (Xnorm e H)) :
    Paper.Conclusion e (data H) (V H) := by
  letI := weyl_finite H
  letI := Fintype.ofFinite (W H)
  obtain ⟨p,hp⟩ := proposition e H t ht
  exact Paper.from_retraction e _ _
    (Paper.restriction e (affine k L) (integrates k L) (fixesCenter k L)) p hp cm

end
end Commuting.Inner
