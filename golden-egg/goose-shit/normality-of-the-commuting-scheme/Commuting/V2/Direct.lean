import Commuting.V2.Lift

/-! On a marked chart every element of the image ring admits a polynomial lift.
Use the lifted multiplication directly, so one need not build two collections
of endomorphisms and then reconstruct the action on all functions. -/
namespace Commuting.V2
open CategoryTheory HomologicalComplex Module LieAlgebra Flag GlobalDual FibreModel Inner
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H}
attribute [local instance] Paper.ambientImage Paper.viaPullback Inner.domain
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2700000

theorem lift_detection {R : Type u} [CommRing R] {θ : Ambient ι k →+* R}
    {π : R →+* (data H).imageRing e} {B : Koszul.Complex R}
    (F : MarkedSections e C θ π B) (hπ : ∀ a, algebraMap (Ambient ι k)
      ((data H).imageRing e) a = π (θ a)) (hs : Function.Surjective π)
    {Y : Koszul.Complex (Ambient ι k)} (y : Y ⟶ via θ B) [QuasiIso y]
    (hp : GlobalDual.Perfect Y) (kp : KProj Y)
    (I : Xnorm e H ≃ₗ[Ambient ι k] Dzero Y (Fintype.card ι))
    (hd : Ginzburg.Parameter.Positive (dual Y (Fintype.card ι)))
    (ha : ∀ (r : R) (u : Y ⟶ Y), Homotopy (u ≫ y) (y ≫ weight θ B r) →
      Acts I u (algebraMap _ (Xnorm e H) (π r))) :
    ∃ τ : Xnorm e H →ₗ[Coord e] Coord e, Detected e H τ := by
  obtain ⟨ρ,⟨hρ⟩⟩ := lift_bracket y F.rho
  letI : IsScalarTower (Ambient ι k) (Coord e) (Xnorm e H) :=
    IsScalarTower.of_algebraMap_eq (R := Ambient ι k) (S := Coord e) (A := Xnorm e H) (fun _ => rfl)
  let τ := (asRestriction ρ).dualTrace.comp I.toLinearMap
  refine ⟨τ.extendScalarsOfSurjective (S := Coord e) Ideal.Quotient.mk_surjective,?_⟩
  intro g x z h
  let O := data H
  let p : O.Param := (g,x,z)
  let φ := (pairEval e (O.first p) (O.second p)).toRingHom
  have hφ : Function.Surjective φ :=
    fun c => ⟨MvPolynomial.C c,by change pairEval e _ _ _ = c; simp [pairEval]⟩
  have hb : bracketIdeal e ≤ RingHom.ker φ := (factors_iff e _ _).mpr (O.commute p)
  obtain ⟨q⟩ := F.evaluate g x z h
  let eq := marked_point O π hπ p
  let Q := Evaluation.replace hφ hb hρ (q.forget eq)
  obtain ⟨s⟩ := directions e (O.ad g) x z h
  let ψ := point e (O.first p) (O.second p) (O.commute p)
  obtain ⟨w,hw,hh⟩ := Restriction.dual_local (Q.pull C.ofT) s ψ (fun _ => rfl) hφ hp hd
  obtain ⟨v,rfl⟩ := I.surjective w
  refine ⟨v,hw,fun f => ?_⟩
  obtain ⟨r,rfl⟩ := hs f
  obtain ⟨u,⟨hu⟩⟩ := lift_homotopy kp.projective kp.bounded y (y ≫ weight θ B r)
  have he := Evaluation.replace_eigen hφ hb hρ (q.forget eq) hp hu (q.scalar eq r)
  change ψ ((asRestriction ρ).dualTrace (I (algebraMap _ (Xnorm e H) (π r) * v))) = _
  rw [← ha r u hu v]
  exact hh u _ (Q.eigen_pull he C.ofT)

namespace SectionModel.Gi453
variable {κ : Type u} [Fintype κ] {t : Basis κ k H} {M : SectionModel e C t} (g : M.Gi453)

theorem direct (D : g.Stacks) :
    ∃ τ : Xnorm e H →ₗ[Coord e] Coord e, Detected e H τ := by
  have kp : KProj g.Y :=
    ⟨g.coherentB.perfect.projective,g.coherentB.b,Syzygy.top_empty g.coherentB Syzygy.polynomial⟩
  obtain ⟨P,hP,h⟩ := D.realize kp
  refine lift_detection M.forms (fun a => ((data H).four_first e t.coord a).symm)
    ((data H).four_basis e t) g.y g.coherentB.perfect kp (dualIdentification P g.J)
    (dual_positive P g.coherentB.perfect fun i hi =>
      (g.coherentB.above i (show (1:ℤ) ≤ i by omega)).of_iso (isoOfQuasiIsoAt g.y i)) ?_
  intro r u hu
  exact adjoint_acts P g.J ((g.equationTwo_multiplies r).replace (fun _ => rfl) hu)
    (adjoint_of_homotopy (h r u hu).some)

end SectionModel.Gi453
end
end Commuting.V2
