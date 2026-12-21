import Commuting.GlobalDual.BracketModel
import Commuting.BidegreeV2.Maps

/-! Restriction of the ambient Koszul complex to a point (x,y) and a
linear subspace. Its differential is contraction by the bracket there. -/
namespace Commuting.FormsV2
open Module GlobalDual Exterior Excess
noncomputable section
universe u
variable {k L V ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    [AddCommGroup V] [Module k V] (e : Basis ι k L) (x y : L) (j : V →ₗ[k] L)

/-- Restrict a polynomial one-form to the subspace given by j. -/
def oneForm : E ι k →ₛₗ[(pairEval e x y).toRingHom] Dual k V where
  toFun f := ∑ i, pairEval e x y (f i) • (e.coord i).comp j
  map_add' a b := by simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum,smul_smul,AlgHom.toRingHom_eq_coe]
    rfl

theorem oneForm_apply (f : E ι k) (v : V) :
    oneForm e x y j f v = ∑ i, pairEval e x y (f i) * e.repr (j v) i := by
  simp only [oneForm,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,Basis.coord_apply]

theorem oneForm_const (l : Dual k L) : oneForm e x y j (form e l) = l.comp j := by
  ext v
  rw [oneForm_apply,LinearMap.comp_apply]
  simpa only [form,pairEval,MvPolynomial.aeval_C,map_sum,map_smul,smul_eq_mul,mul_comm]
    using congrArg l (e.sum_repr (j v))

theorem oneForm_d (z : V) (hz : j z = ⁅x,y⁆) (f : E ι k) :
    oneForm e x y j f z = pairEval e x y (dMinusOne e f) := by
  rw [oneForm_apply,hz,dMinusOne,Fintype.linearCombination_apply,map_sum]
  simp only [smul_eq_mul,map_mul,equation_eval]

def atPoint (r : ℕ) :
    low (Kg e) r →ₛₗ[(pairEval e x y).toRingHom] ↥(⋀[k]^r (Dual k V)) :=
  (semiPower (oneForm e x y j) r).comp (wedgeIso e r).hom.hom

theorem atPoint_in (r : ℕ) (v : Wedge ι k r) :
    atPoint e x y j r (wedgeIn e r v) = semiPower (oneForm e x y j) r v :=
  congrArg (semiPower (oneForm e x y j) r) ((wedgeIso e r).toLinearEquiv.apply_symm_apply v)

theorem atPoint_ordered (r : ℕ) (α : Fin r → Dual k L) :
    atPoint e x y j r (wedgeIn e r (ordered e α)) =
      exteriorPower.ιMulti k r (fun i => (α i).comp j) := by
  rw [atPoint_in,ordered,semi_multi]
  exact congrArg (exteriorPower.ιMulti k r) (funext fun i => oneForm_const e x y j (α i))

theorem atPoint_d (z : V) (hz : j z = ⁅x,y⁆) (r : ℕ) (w : low (Kg e) (r+1)) :
    atPoint e x y j r (δ (Kg e) r w) =
      differential (Dual.eval k V z) r (atPoint e x y j (r+1) w) := by
  obtain ⟨v,hv⟩ := (wedgeIso e (r+1)).symm.toLinearEquiv.surjective w
  change wedgeIn e (r+1) v = w at hv
  rw [← hv,wedge_comm,atPoint_in,atPoint_in]
  exact Subtype.ext (BidegreeV2.contraction_map (oneForm e x y j)
    (d := dMinusOne e) (d' := Dual.eval k V z) (oneForm_d e x y j z hz) v.property).symm

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 650000 in
theorem atPoint_pull (f : V →ₗ[k] V) (j' : V →ₗ[k] L) (h : j.comp f = j')
    (r : ℕ) (w : low (Kg e) r) :
    ExteriorAlgebra.map f.dualMap (atPoint e x y j r w).val =
      (atPoint e x y j' r w).val := by
  subst j'
  have he (l : E ι k) : f.dualMap (oneForm e x y j l) = oneForm e x y (j.comp f) l := by
    ext v
    change oneForm e x y j l (f v) = _
    rw [oneForm_apply,oneForm_apply]
    rfl
  let v : Wedge ι k r := (wedgeIso e r).hom w
  change ExteriorAlgebra.map f.dualMap (semiExterior (oneForm e x y j) v.val) =
    semiExterior (oneForm e x y (j.comp f)) v.val
  generalize v.val = z
  induction z using ExteriorAlgebra.induction with
  | algebraMap a => rw [semi_algebra,semi_algebra,AlgHom.commutes]
  | ι a => rw [semi_ι,semi_ι,ExteriorAlgebra.map_apply_ι,he]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

end
end Commuting.FormsV2
