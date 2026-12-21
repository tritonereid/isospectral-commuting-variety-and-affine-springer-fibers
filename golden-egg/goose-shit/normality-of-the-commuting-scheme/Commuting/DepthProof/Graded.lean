import Commuting.DepthProof.Degree
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Canonical representatives of every homogeneous homology class. -/
namespace Commuting.Excess.Family
open Exterior ExteriorAlgebra Module TensorProduct Exterior.Splitting
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Family R I M)

def inclusion (n : ℕ) : (⋀[R]^n P.tangent) →ₗ[R] V R I M n :=
  (take n).comp (P.cycles.comp (⋀[R]^n P.tangent).subtype)

theorem forget_inclusion (n : ℕ) (x : ⋀[R]^n P.tangent) :
    forget n (P.inclusion n x) = P.cycles x.val := by
  let y : ⋀[R]^n M := ⟨_,map_degree P.tangent.subtype x.property⟩
  change forget n (take n ((1 : Pol R I) ⊗ₜ[R] y.val)) = _
  rw [take_pure,piece_eq,forget_pure]
  rfl

theorem inclusion_wedge (n : ℕ) (v : Fin n → P.tangent) :
    P.inclusion n (exteriorPower.ιMulti R n v) =
      (1 : Pol R I) ⊗ₜ[R] exteriorPower.ιMulti R n (P.tangent.subtype ∘ v) := by
  apply forget_injective
  rw [forget_inclusion,cycles_apply,forget_pure,exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti]
  rfl

variable [Fintype I]

theorem delta_inclusion (n : ℕ) (x : ⋀[R]^(n+1) P.tangent) :
    P.delta n (P.inclusion (n+1) x) = 0 := by
  apply forget_injective
  rw [forget_delta,forget_inclusion,d_cycles,map_zero]

theorem graded (n : ℕ) (x : V R I M n) (hx : P.d (forget n x) = 0) :
    ∃! z : ⋀[R]^n P.tangent, ∃ y, P.delta n y = x - P.inclusion n z := by
  have he : P.read (forget n x) ∈ ⋀[R]^n P.tangent := by
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add,map_add]; exact add_mem ha hb
    | tmul f v =>
      rw [forget_pure,read_pure]
      exact Submodule.smul_mem _ _ (map_degree _ v.property)
  let z : ⋀[R]^n P.tangent := ⟨_,he⟩
  refine ⟨z,?_,?_⟩
  · obtain ⟨y,hy⟩ := P.cut_d Finset.univ _ hx
    have h := congrArg (take n) hy
    rw [take_d,cut_all,map_sub,take_forget] at h
    exact ⟨_,h⟩
  · rintro w ⟨y,hy⟩
    have h := congrArg (P.read ∘ forget n) hy
    rw [Function.comp_apply,Function.comp_apply,forget_delta,read_d,map_sub,
      forget_inclusion,map_sub,read_cycles,eq_comm,sub_eq_zero] at h
    exact Subtype.ext h.symm

theorem graded_zero (x : V R I M 0) :
    ∃! z : ⋀[R]^0 P.tangent, ∃ y, P.delta 0 y = x - P.inclusion 0 z :=
  P.graded 0 x (P.d_zero x)

theorem graded_succ (n : ℕ) (x : V R I M (n+1)) (hx : P.delta n x = 0) :
    ∃! z : ⋀[R]^(n+1) P.tangent, ∃ y, P.delta (n+1) y = x - P.inclusion (n+1) z :=
  P.graded (n+1) x (by rw [← forget_delta,hx,map_zero])

end
end Commuting.Excess.Family
