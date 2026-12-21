import Commuting.Leibniz
import Commuting.GlobalDual.ExteriorBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Regular change of frame on exterior powers and duals. -/
namespace Commuting.LayerV2
open Exterior ExteriorAlgebra GlobalDual Module
noncomputable section
universe u
variable {P k V U : Type u} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U]

instance finite_exterior [FiniteDimensional k V] : FiniteDimensional k (ExteriorAlgebra k V) := by
  let b := finBasis k V
  let I := Fin (finrank k V + 1)
  let E := fun i : I => ↥(⋀[k]^i.val V)
  letI : ∀ i, FiniteDimensional k (E i) := fun i => Module.Finite.of_basis (wedgeBasis b i.val)
  let e := DirectSum.decomposeLinearEquiv (fun i => ⋀[k]^i V)
  let c := DirectSum.component k ℕ (fun i => ↥(⋀[k]^i V))
  refine FiniteDimensional.of_injective (LinearMap.pi fun i : I =>
    (c i.val).comp e.toLinearMap) ?_
  intro x y h
  refine e.injective (DirectSum.ext_component k fun i => ?_)
  by_cases hi : i < finrank k V + 1
  · exact congrFun h ⟨i,hi⟩
  haveI : Subsingleton ↥(⋀[k]^i V) := by
    rw [above_rank b (by rw [Fintype.card_fin]; omega)]
    infer_instance
  exact Subsingleton.elim _ _

variable (S : Subalgebra k (P → k))

theorem regular_mul [FiniteDimensional k U] {x y : P → ExteriorAlgebra k U}
    (hx : ∀ ℓ : Dual k (ExteriorAlgebra k U), (fun p => ℓ (x p)) ∈ S)
    (hy : ∀ ℓ : Dual k (ExteriorAlgebra k U), (fun p => ℓ (y p)) ∈ S)
    (ℓ : Dual k (ExteriorAlgebra k U)) : (fun p => ℓ (x p * y p)) ∈ S := by
  let b := finBasis k (ExteriorAlgebra k U)
  have he : (fun p => ℓ (x p * y p)) = ∑ i, fun p => b.coord i (x p) * ℓ (b i * y p) := by
    funext p
    nth_rw 1 [← b.sum_repr (x p)]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
      Finset.sum_apply,Basis.coord_apply]
  rw [he]
  exact S.sum_mem fun i _ => S.mul_mem (hx (b.coord i)) (hy (ℓ.comp (LinearMap.mul k _ (b i))))

variable (f : P → V →ₗ[k] U)
    (hf : ∀ v, ∀ ℓ : Dual k U, (fun p => ℓ (f p v)) ∈ S)
include hf

theorem regular_dual [FiniteDimensional k V] (g : Dual k U) (ℓ : Dual k (Dual k V)) :
    (fun p => ℓ ((f p).dualMap g)) ∈ S := by
  obtain ⟨v,rfl⟩ := (evalEquiv k V).surjective ℓ
  exact hf v g

theorem regular_exterior [FiniteDimensional k U] (x : ExteriorAlgebra k V) :
    ∀ ℓ : Dual k (ExteriorAlgebra k U), (fun p => ℓ (ExteriorAlgebra.map (f p) x)) ∈ S := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro ℓ
    simp_rw [AlgHom.commutes]
    exact S.algebraMap_mem _
  | ι v =>
    intro ℓ
    simp_rw [map_apply_ι]
    exact hf v (ℓ.comp (ι k))
  | add x y hx hy =>
    intro ℓ
    simp_rw [map_add]
    exact S.add_mem (hx ℓ) (hy ℓ)
  | mul x y hx hy =>
    simp_rw [map_mul]
    exact regular_mul S (x := fun p => ExteriorAlgebra.map (f p) x)
      (y := fun p => ExteriorAlgebra.map (f p) y) hx hy

end
end Commuting.LayerV2
