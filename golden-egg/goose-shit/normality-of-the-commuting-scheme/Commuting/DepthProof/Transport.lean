import Commuting.DepthProof.Extend
import Commuting.DepthProof.Stage

/-! Changes of basis of Koszul generators on an arbitrary chart.
This permits an independent frame of the ambient coordinates on
each affine intersection. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra
noncomputable section
universe u
variable {A I N M : Type u} [CommRing A] [AddCommGroup N] [Module A N]
    [AddCommGroup M] [Module A M] (w : N ≃ₗ[A] M)

theorem ext_inverse (p : ℕ) (x : V A I N p) :
    extend (induced w.symm.toLinearMap p) (extend (induced w.toLinearMap p) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul f a =>
    rw [extend_pure,extend_pure]
    congr 1
    apply Subtype.ext
    have h : (ExteriorAlgebra.map w.symm.toLinearMap).comp
        (ExteriorAlgebra.map w.toLinearMap) = AlgHom.id A _ := by
      ext v
      simp
    exact DFunLike.congr_fun h a.val

def onV (p : ℕ) : V A I N p ≃ₗ[A] V A I M p :=
  LinearEquiv.ofLinear (extend (induced w.toLinearMap p)) (extend (induced w.symm.toLinearMap p))
    (LinearMap.ext (ext_inverse w.symm p)) (LinearMap.ext (ext_inverse w p))

theorem onV_pure (p : ℕ) (f : Pol A I) (x : ⋀[A]^p N) :
    onV w p (f ⊗ₜ[A] x) = f ⊗ₜ[A] induced w.toLinearMap p x :=
  extend_pure _ f x

theorem onV_boundary [Fintype I] {m : I → Dual A M} {n : I → Dual A N}
    (h : ∀ i v, m i (w v) = n i v) (p : ℕ) (x : V A I N (p+1)) :
    onV w p (boundary n p x) = boundary m p (onV w (p+1) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul f a =>
    rw [boundary_pure,map_sum,onV_pure,boundary_pure]
    apply Finset.sum_congr rfl
    intro i _
    rw [onV_pure]
    congr 1
    exact Subtype.ext (natural (n i) w.toLinearMap (m i) (h i) a.property).symm

variable {R : Type u} [CommRing R] {F : Sites R} (S T : Stage F)

structure Reframe where
  change : ∀ c, (S c).M ≃ₗ[(F.base c).A] (T c).M
  compat : ∀ c i v, (T c).forms i (change c v) = (S c).forms i v

namespace Reframe
variable {S T} (e : Reframe S T)

def map (p : ℕ) : S.Raw p ≃+ T.Raw p where
  toFun x c := onV (e.change c) p (x c)
  invFun x c := (onV (e.change c) p).symm (x c)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' x y := funext fun c => map_add _ (x c) (y c)

theorem map_diff (p : ℕ) (x : S.Raw (p+1)) :
    e.map p (S.diff p x) = T.diff p (e.map (p+1) x) :=
  funext fun c => onV_boundary (e.change c) (e.compat c) p (x c)

theorem map_mul (p : ℕ) (r : R) (x : S.Raw p) :
    e.map p (S.mul p r x) = T.mul p r (e.map p x) :=
  funext fun c => extend_times (induced (e.change c).toLinearMap p) ((F.base c).action r) (x c)

end Reframe

variable {S T} {K : Koszul.Complex R} {q : ℤ}

def Stage.Model.reframe (P : S.Model K q) (e : Reframe S T) : T.Model K q where
  outside := P.outside
  coord i p hp := (P.coord i p hp).trans (e.map p)
  matrix i p hp x := (congrArg (e.map p) (P.matrix i p hp x)).trans (e.map_diff _ _)
  action i p hp r x := (congrArg (e.map p) (P.action i p hp r x)).trans (e.map_mul _ _ _)

end
end Commuting.Excess
