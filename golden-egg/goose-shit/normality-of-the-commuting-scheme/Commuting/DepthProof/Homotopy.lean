import Commuting.DepthProof.Projection
import Commuting.DepthProof.Division

/-! Explicit homotopies for a family of fibrewise linear equations.
The differential itself is independent of the chosen lifts. -/
namespace Commuting.Excess
open Exterior ExteriorAlgebra Module TensorProduct MvPolynomial Koszul
noncomputable section
universe u
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

abbrev Total (R I M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :=
  Pol R I ⊗[R] ExteriorAlgebra R M

namespace Family
variable (P : Family R I M)

def step (i : I) : Module.End R (Total R I M) :=
  TensorProduct.map (LinearMap.mul R _ (X i)) (contraction (P.coord i))

def h (i : I) : Module.End R (Total R I M) :=
  TensorProduct.map (dropX i) (LinearMap.mul R _ (ι R (P.lift i)))

def cut (s : Finset I) : Module.End R (Total R I M) :=
  TensorProduct.map (kill (s : Set I)).toLinearMap (ExteriorAlgebra.map (P.away s)).toLinearMap

theorem step_pure (i : I) (f : Pol R I) (x : ExteriorAlgebra R M) :
    P.step i (f ⊗ₜ[R] x) = (X i * f) ⊗ₜ[R] contraction (P.coord i) x := by
  rw [step,TensorProduct.map_tmul]
  rfl

theorem h_pure (i : I) (f : Pol R I) (x : ExteriorAlgebra R M) :
    P.h i (f ⊗ₜ[R] x) = (dropX i f) ⊗ₜ[R] (ι R (P.lift i) * x) := by
  rw [h,TensorProduct.map_tmul]
  rfl

theorem cut_pure (s : Finset I) (f : Pol R I) (x : ExteriorAlgebra R M) :
    P.cut s (f ⊗ₜ[R] x) = (kill (s : Set I) f) ⊗ₜ[R] (ExteriorAlgebra.map (P.away s) x) := by
  rw [cut,TensorProduct.map_tmul]
  rfl

theorem step_square (i : I) (x : Total R I M) : P.step i (P.step i x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul f x => rw [step_pure,step_pure,square,tmul_zero]

theorem step_swap (i j : I) (x : Total R I M) : P.step i (P.step j x) = -P.step j (P.step i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | tmul f x =>
    simp only [step_pure]
    rw [mul_left_comm (X i) (X j),contraction,contraction,CliffordAlgebra.contractLeft_comm,
      TensorProduct.tmul_neg]

theorem homotopy_same (i : I) (x : Total R I M) :
    P.step i (P.h i x) + P.h i (P.step i x) = x - P.cut {i} x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy,map_add,add_sub_add_comm]
  | tmul f x =>
    have he : P.away {i} = remove (P.coord i) (P.lift i) := by simp [away,remove]
    rw [h_pure,step_pure,step_pure,h_pure,cut_pure,he,remove_exterior,generator,
      show P.coord i (P.lift i) = 1 from P.single i,one_smul,dropX_self,mul_dropX,
      Finset.coe_singleton,TensorProduct.sub_tmul,TensorProduct.tmul_sub,TensorProduct.tmul_sub]
    abel

theorem homotopy_other (i j : I) (hne : j ≠ i) (x : Total R I M) :
    P.step j (P.h i x) + P.h i (P.step j x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy,add_zero]
  | tmul f x =>
    rw [h_pure,step_pure,step_pure,h_pure,dropX_other _ hne,generator,
      show P.coord j (P.lift i) = 0 from P.other i j hne.symm,zero_smul,zero_sub,
      TensorProduct.tmul_neg,neg_add_cancel]

theorem cut_insert [DecidableEq I] (s : Finset I) {i : I} (hi : i ∉ s) (x : Total R I M) :
    P.cut {i} (P.cut s x) = P.cut (insert i s) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul f x =>
    have he : P.away {i} = remove (P.coord i) (P.lift i) := by simp [away,remove]
    rw [cut_pure,cut_pure,cut_pure,Finset.coe_singleton,kill_add,Finset.coe_insert,
      he,P.away_insert _ hi,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]

theorem cut_empty (x : Total R I M) : P.cut ∅ x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul f x =>
    have he : ExteriorAlgebra.map (LinearMap.id : Module.End R M) = AlgHom.id R _ := by
      ext; simp
    rw [cut_pure,away_empty,he,Finset.coe_empty,kill_empty]
    rfl

variable [Fintype I]

def d : Module.End R (Total R I M) := ∑ i, P.step i

theorem d_apply (x : Total R I M) : P.d x = ∑ i, P.step i x := LinearMap.sum_apply _ _ _

omit [Fintype I] in
private theorem double (s : Finset I) (x : Total R I M) :
    (∑ i ∈ s, ∑ j ∈ s, P.step i (P.step j x)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib,step_square,ih,zero_add,add_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [P.step_swap i j,neg_add_cancel]

theorem d_square (x : Total R I M) : P.d (P.d x) = 0 := by
  simp only [d_apply,map_sum]
  rw [Finset.sum_comm]
  exact P.double Finset.univ x

theorem homotopy (i : I) (x : Total R I M) :
    P.d (P.h i x) + P.h i (P.d x) = x - P.cut {i} x := by
  classical
  rw [d_apply,d_apply,map_sum,← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · exact P.homotopy_same _ _
  · exact fun j _ hj => P.homotopy_other i j hj x
  · exact fun hn => (hn (Finset.mem_univ i)).elim

end Family
end
end Commuting.Excess
