import Commuting.Etale.Criterion
import Commuting.Smooth.Open
import Commuting.Stabilizer.Free
import Commuting.Chevalley

/-! Testing the Weyl action directly on the closed points of the
isospectral variety. Points on the boundary of the image are allowed. -/
namespace Commuting.OrbitData
open Module MvPolynomial
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L) (P : OrbitData k L G) (b : Bool)
    {W : Type u} [Group W] (V : Reparam P W)

scoped instance projectedAlgebra : Algebra (Coord e) (P.imageRing e) :=
  (P.projection e).toAlgebra

def weyl : W →* (P.imageRing e ≃ₐ[Coord e] P.imageRing e) where
  toFun w := AlgEquiv.ofRingEquiv (f := V.action e w) fun z => Subtype.ext (V.fixed e w z)
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (map_one (V.action e)) x
  map_mul' w v := AlgEquiv.ext fun x => DFunLike.congr_fun (map_mul (V.action e) w v) x

def form : Dual k P.t →ₗ[k] P.imageRing e := if b then P.rightForm e else P.leftForm e

variable [FiniteDimensional k L]

def cartanCoord (φ : P.imageRing e →ₐ[k] k) : P.t :=
  (evalEquiv k P.t).symm (φ.toLinearMap.comp (P.form e b))

theorem eval_form (φ : P.imageRing e →ₐ[k] k) (l : Dual k P.t) :
    φ (P.form e b l) = l (P.cartanCoord e b φ) := by
  unfold cartanCoord
  rw [apply_evalEquiv_symm_apply]
  rfl

omit [FiniteDimensional k L] in
theorem form_act (w : W) (l : Dual k P.t) :
    P.weyl e V w (P.form e b l) = P.form e b (l.comp (V.linear w)) := by
  apply Subtype.ext
  funext p
  cases b
  · exact congrArg l (V.a w p)
  · exact congrArg l (V.b w p)

theorem coord_fixed (φ : P.imageRing e →ₐ[k] k) (w : W)
    (hw : ∀ z, φ (P.weyl e V w z) = φ z) :
    V.linear w (P.cartanCoord e b φ) = P.cartanCoord e b φ := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k _).mp
  intro l
  have h := hw (P.form e b l)
  rw [form_act,eval_form,eval_form] at h
  rw [map_sub,sub_eq_zero]
  exact h

def specializeParam (p : P.Param) : P.imageRing e →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : P.Param => k) p).comp (P.imageRing e).val

def cartanMap : MvPolynomial ι k →ₐ[k] P.imageRing e :=
  aeval (fun i => P.form e b ((e.coord i).comp P.t.subtype))

theorem cartan_eval (φ : P.imageRing e →ₐ[k] k) (f : MvPolynomial ι k) :
    φ (P.cartanMap e b f) = aeval (e.equivFun (P.cartanCoord e b φ : L)) f := by
  have he : φ.comp (P.cartanMap e b) = aeval (e.equivFun (P.cartanCoord e b φ : L)) := by
    ext i
    rw [AlgHom.comp_apply,cartanMap,aeval_X,aeval_X,eval_form]
    rfl
  exact DFunLike.congr_fun he f

theorem param_coord (p : P.Param) :
    P.cartanCoord e b (P.specializeParam e p) = if b then p.2.2 else p.2.1 := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub,sub_eq_zero,← eval_form]
  cases b <;> rfl

variable [DecidableEq ι]

theorem projected_disc :
    P.projection e (Regular.atChart e b) = P.cartanMap e b (Regular.disc e) := by
  apply Subtype.ext
  funext p
  change point e _ _ (P.commute p) (Regular.atChart e b) =
    P.specializeParam e p (P.cartanMap e b (Regular.disc e))
  rw [Regular.chart_eval,cartan_eval,param_coord,Regular.disc,Regular.specialize,Regular.specialize]
  cases b <;> exact congrArg (fun q : Polynomial k => q.coeff (LieAlgebra.rank k L))
    (Regular.invariant (P.ad p.1) _)

theorem coord_regular (φ : P.imageRing e →ₐ[k] k)
    (hd : φ (P.projection e (Regular.atChart e b)) ≠ 0) :
    LieAlgebra.IsRegular k (P.cartanCoord e b φ : L) := by
  rwa [projected_disc,cartan_eval,Regular.is_regular] at hd

end
end Commuting.OrbitData
