import Commuting.DepthProof.Homotopy

/-! The natural inclusion of the exterior algebra of the excess
kernel is an isomorphism on homology. -/
namespace Commuting.Excess.Family
open Exterior ExteriorAlgebra Module TensorProduct MvPolynomial
noncomputable section
universe u
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Family R I M)

/-- This map, unlike the homotopy inverse, involves no choice of splitting. -/
def cycles : ExteriorAlgebra R P.tangent →ₗ[R] Total R I M :=
  (TensorProduct.mk R _ _ (1 : Pol R I)).comp (ExteriorAlgebra.map P.tangent.subtype).toLinearMap

theorem cycles_apply (x : ExteriorAlgebra R P.tangent) :
    P.cycles x = (1 : Pol R I) ⊗ₜ[R] ExteriorAlgebra.map P.tangent.subtype x := rfl

variable [Fintype I]

def read : Total R I M →ₗ[R] ExteriorAlgebra R P.tangent :=
  (TensorProduct.lid R _).toLinearMap.comp (TensorProduct.map
    (aeval (0 : I → R) : Pol R I →ₐ[R] R).toLinearMap
    (ExteriorAlgebra.map P.transverse).toLinearMap)

theorem read_pure (f : Pol R I) (x : ExteriorAlgebra R M) :
    P.read (f ⊗ₜ[R] x) = constantCoeff f • ExteriorAlgebra.map P.transverse x := by
  simp [read]

theorem read_cycles (x : ExteriorAlgebra R P.tangent) : P.read (P.cycles x) = x := by
  have he : (ExteriorAlgebra.map P.transverse).comp (ExteriorAlgebra.map P.tangent.subtype) =
      AlgHom.id R _ := by
    rw [ExteriorAlgebra.map_comp_map,P.transverse_left]
    ext; simp
  rw [cycles_apply,read_pure,map_one,one_smul,← AlgHom.comp_apply,he]
  rfl

theorem cut_all (x : Total R I M) : P.cut Finset.univ x = P.cycles (P.read x) := by
  have ht : (ExteriorAlgebra.map P.tangent.subtype).comp (ExteriorAlgebra.map P.transverse) =
      ExteriorAlgebra.map (P.away Finset.univ) := by
    rw [ExteriorAlgebra.map_comp_map]
    rfl
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  | tmul f x =>
    rw [cut_pure,Finset.coe_univ,kill_all,read_pure,map_smul,cycles_apply,← ht,
      AlgHom.comp_apply,TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
    rfl

theorem read_d (x : Total R I M) : P.read (P.d x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul f x => simp [d_apply,step_pure,read_pure]

theorem d_cycles (x : ExteriorAlgebra R P.tangent) : P.d (P.cycles x) = 0 := by
  rw [d_apply,cycles_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he : contraction (P.coord i) (ExteriorAlgebra.map P.tangent.subtype x) = 0 := by
    have hu (m : P.tangent) : P.coord i (P.tangent.subtype m) = (0 : Dual R P.tangent) m :=
      congrFun (LinearMap.mem_ker.mp m.property) i
    induction x using DirectSum.Decomposition.inductionOn (fun n => ⋀[R]^n P.tangent) with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | homogeneous x =>
      rw [natural (0 : Dual R P.tangent) _ _ hu x.property]
      simp [contraction]
  rw [step_pure,he,TensorProduct.tmul_zero]

theorem cut_d (s : Finset I) (x : Total R I M) (hx : P.d x = 0) :
    ∃ y, P.d y = x - P.cut s x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by rw [map_zero,cut_empty,sub_self]⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    have hz : P.d (P.cut s x) = 0 := by
      have h := P.d_square y
      rw [hy,map_sub,hx,zero_sub,neg_eq_zero] at h
      exact h
    have h := P.homotopy i (P.cut s x)
    rw [hz,map_zero,add_zero,P.cut_insert s hi] at h
    exact ⟨y + P.h i (P.cut s x),by rw [map_add,h,hy]; abel⟩

theorem representatives (x : Total R I M) (hx : P.d x = 0) :
    ∃! z : ExteriorAlgebra R P.tangent, ∃ y, P.d y = x - P.cycles z := by
  refine ⟨P.read x,by dsimp only; rw [← cut_all]; exact P.cut_d _ x hx,?_⟩
  rintro z ⟨y,hy⟩
  have h := congrArg P.read hy
  rw [read_d,map_sub,read_cycles,eq_comm,sub_eq_zero] at h
  exact h.symm

end
end Commuting.Excess.Family
