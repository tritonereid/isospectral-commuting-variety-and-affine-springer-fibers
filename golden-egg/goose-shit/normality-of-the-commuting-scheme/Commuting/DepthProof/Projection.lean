import Commuting.FlagDifferential

/-! Orthogonal coordinate projectors on the exterior algebra of a
split surjection, with the splitting only used in the proof of exactness. -/
namespace Commuting.Excess
open Exterior ExteriorAlgebra Module DirectSum
noncomputable section
universe u
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

def remove (d : Dual R M) (z : M) : Module.End R M :=
  LinearMap.id - d.smulRight z

theorem remove_apply (d : Dual R M) (z x : M) : remove d z x = x - d x • z := rfl

theorem remove_exterior (d : Dual R M) (z : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map (remove d z) x = x - ι R z * contraction d x := by
  induction x using Decomposition.inductionOn (fun n => ⋀[R]^n M) with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,mul_add,add_sub_add_comm]
  | homogeneous x =>
    obtain ⟨x,hx⟩ := x
    dsimp only
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes,show contraction d (algebraMap R _ r) = 0 from
        CliffordAlgebra.contractLeft_algebraMap _ d r,mul_zero,sub_zero]
    | add a b _ _ _ ha hb => rw [map_add,ha,hb,map_add,mul_add,add_sub_add_comm]
    | mem_mul m hm n y hy ih =>
      obtain ⟨v,rfl⟩ := hm
      have he : ι R v * ι R z = -(ι R z * ι R v) :=
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
      rw [map_mul,map_apply_ι,remove_apply,map_sub,map_smul,ih,generator,sub_mul,
        mul_sub,mul_sub,← mul_assoc,← mul_assoc,he,neg_mul,smul_mul_assoc,smul_mul_assoc,
        ι_sq_zero,smul_zero,zero_mul,sub_zero,mul_sub,mul_smul_comm,← mul_assoc]
      abel

structure Family (R I M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  equations : M →ₗ[R] (I → R)
  lift : I → M
  single : ∀ i, equations (lift i) i = 1
  other : ∀ i j, i ≠ j → equations (lift i) j = 0

namespace Family
variable (P : Family R I M)
def coord (i : I) : Dual R M := (LinearMap.proj i).comp P.equations
abbrev tangent := LinearMap.ker P.equations

def away (s : Finset I) : Module.End R M :=
  LinearMap.id - ∑ i ∈ s, (P.coord i).smulRight (P.lift i)

theorem away_apply (s : Finset I) (x : M) : P.away s x = x - ∑ i ∈ s, P.coord i x • P.lift i := by
  simp [away,LinearMap.sum_apply]

theorem away_same (s : Finset I) {i : I} (hi : i ∈ s) (x : M) :
    P.coord i (P.away s x) = 0 := by
  rw [away_apply,map_sub,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,show P.coord i (P.lift i) = 1 from P.single _,smul_eq_mul,mul_one,sub_self]
  · intro j _ hj
    rw [map_smul,show P.coord i (P.lift j) = 0 from P.other _ _ hj,smul_zero]
  · exact fun h => (h hi).elim

theorem away_other (s : Finset I) {i : I} (hi : i ∉ s) (x : M) :
    P.coord i (P.away s x) = P.coord i x := by
  rw [away_apply,map_sub,map_sum,Finset.sum_eq_zero,sub_zero]
  intro j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  rw [map_smul,show P.coord i (P.lift j) = 0 from P.other _ _ h,smul_zero]

theorem away_insert [DecidableEq I] (s : Finset I) {i : I} (hi : i ∉ s) :
    P.away (insert i s) = (remove (P.coord i) (P.lift i)).comp (P.away s) := by
  ext x
  rw [away_apply,Finset.sum_insert hi,LinearMap.comp_apply,remove_apply,P.away_other _ hi,away_apply]
  abel

theorem away_empty : P.away ∅ = LinearMap.id := by ext; simp [away_apply]

variable [Fintype I]

def transverse : M →ₗ[R] P.tangent :=
  (P.away Finset.univ).codRestrict _ fun x => LinearMap.mem_ker.mpr
    (funext fun i => P.away_same _ (Finset.mem_univ i) x)

theorem transverse_left : P.transverse.comp P.tangent.subtype = LinearMap.id := by
  ext x
  change P.away Finset.univ x.val = x.val
  have he (i : I) : P.coord i x.val = 0 := congrFun (LinearMap.mem_ker.mp x.property) i
  simp [away_apply,he]

end Family
end
end Commuting.Excess
