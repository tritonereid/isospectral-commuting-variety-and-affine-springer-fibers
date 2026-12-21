import Commuting.FlagDifferential
import Commuting.GlobalDual.ExteriorBasis

/-! Coordinates in a split exterior algebra. Cartan factors are written first. -/
namespace Commuting.LayerV2
open Exterior Exterior.Splitting ExteriorAlgebra GlobalDual Module TensorProduct DirectSum
noncomputable section
universe u
variable {A M T N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup T] [Module A T] [AddCommGroup N] [Module A N] {r : ℕ}
    (D : Splitting A T N M) (b : Basis (Fin r) A T)

def put (j : ℕ) (s : Fin j ↪o Fin r) : ExteriorAlgebra A N →ₗ[A] ExteriorAlgebra A M :=
  (LinearMap.mul A _ (ExteriorAlgebra.map D.a (wedgeBasis b j s).val)).comp
    (ExteriorAlgebra.map D.s).toLinearMap

def read (j : ℕ) (s : Fin j ↪o Fin r) : ExteriorAlgebra A M →ₗ[A] ExteriorAlgebra A N :=
  (TensorProduct.lid A _).toLinearMap.comp
    ((TensorProduct.map ((wedgeBasis b j).coord s) LinearMap.id).comp (D.scan j))

theorem put_eq (j : ℕ) (s : Fin j ↪o Fin r) (x : ExteriorAlgebra A N) :
    put D b j s x = ExteriorAlgebra.map D.a (wedgeBasis b j s).val * ExteriorAlgebra.map D.s x :=
  rfl

theorem put_degree (j : ℕ) (s : Fin j ↪o Fin r) {q : ℕ} (x : ⋀[A]^q N) :
    put D b j s x.val ∈ ⋀[A]^(j+q) M :=
  SetLike.GradedMul.mul_mem (map_degree D.a (wedgeBasis b j s).property) (map_degree D.s x.property)

theorem read_put (j : ℕ) (s : Fin j ↪o Fin r) (x : ExteriorAlgebra A N) :
    read D b j s (put D b j s x) = x := by
  simp [read,put_eq,D.scan_pure,piece_eq,Basis.coord_apply]

theorem read_put_other (j : ℕ) (s t : Fin j ↪o Fin r) (h : t ≠ s) (x : ExteriorAlgebra A N) :
    read D b j s (put D b j t x) = 0 := by
  simp [read,put_eq,D.scan_pure,piece_eq,Basis.coord_apply,h]

theorem read_put_ne {j i : ℕ} (s : Fin j ↪o Fin r) (t : Fin i ↪o Fin r) (h : i ≠ j)
    (x : ExteriorAlgebra A N) : read D b j s (put D b i t x) = 0 := by
  simp [read,put_eq,D.scan_pure,piece_zero h (wedgeBasis b i t).property]

/-- Additive induction on split monomials of a given total degree. -/
theorem induction {p : ℕ} (C : ExteriorAlgebra A M → Prop) (zero : C 0)
    (add : ∀ x y, C x → C y → C (x+y))
    (pure : ∀ j q, j+q = p → ∀ (s : Fin j ↪o Fin r) (x : ⋀[A]^q N), C (put D b j s x.val))
    {x : ExteriorAlgebra A M} (hx : x ∈ ⋀[A]^p M) : C x := by
  suffices ∀ z, C (piece A M p (D.tensorIso z)).val by
    simpa only [D.tensorIso.apply_symm_apply,piece_eq p (⟨x,hx⟩ : ⋀[A]^p M)] using
      this (D.tensorIso.symm x)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simpa using zero
  | add x y hx hy => simpa only [map_add,Submodule.coe_add] using add _ _ hx hy
  | tmul x y =>
    induction x using Decomposition.inductionOn (fun n => ⋀[A]^n T) with
    | zero => simpa using zero
    | add x z hx hz => simpa only [add_tmul,map_add,Submodule.coe_add] using add _ _ hx hz
    | @homogeneous j x =>
      induction y using Decomposition.inductionOn (fun n => ⋀[A]^n N) with
      | zero => simpa using zero
      | add y z hy hz => simpa only [tmul_add,map_add,Submodule.coe_add] using add _ _ hy hz
      | @homogeneous q y =>
        rw [← (wedgeBasis b j).sum_repr x,Submodule.coe_sum,sum_tmul,map_sum,map_sum,Submodule.coe_sum]
        refine Finset.sum_induction _ _ (fun a c => add a c) zero (fun s _ => ?_)
        rw [Submodule.coe_smul,smul_tmul,D.tensorIso_pure]
        let w : ⋀[A]^q N := (wedgeBasis b j).repr x s • y
        change C (piece A M p (put D b j s w.val)).val
        by_cases h : j+q = p
        · subst p
          exact (congrArg C (congrArg Subtype.val (piece_eq _
            (⟨_,put_degree D b j s w⟩ : ⋀[A]^(j+q) M)))).mpr (pure j q rfl s w)
        rw [piece_zero h (put_degree D b j s w)]
        exact zero

end
end Commuting.LayerV2
