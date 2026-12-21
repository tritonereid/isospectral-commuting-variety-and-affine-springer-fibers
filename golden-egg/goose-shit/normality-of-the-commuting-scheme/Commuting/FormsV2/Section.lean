import Commuting.FormsV2.Evaluation
import Commuting.FormsV2.Assemble
import Commuting.LayerV2.Actual
import Commuting.V2.Model

/-! Restriction to the tautological Borel as a morphism of complexes.
A change of representative on an overlap is exactly the pullback on
exterior forms, so the Čech coboundary is zero. -/
namespace Commuting.V2
open Module LieAlgebra Flag GlobalDual FormsV2 Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (e : Basis ι k L) (C : Chamber H) (t : Basis κ k H)
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1600000

def restrictForms (n : ℕ) :
    low (Kg e) n →ₛₗ[ambient ι κ k] (nerve e C t).A (Dual k C.b) 0 where
  toFun x p := (FormsV2.eval e p 0 n x).val
  map_add' x y := funext fun p => congrArg Subtype.val (map_add (FormsV2.eval e p 0 n) x y)
  map_smul' a x := by
    funext p
    change (FormsV2.eval e p 0 n (a • x)).val =
      four e C t 0 (MvPolynomial.rename Sum.inl a) p • (FormsV2.eval e p 0 n x).val
    rw [map_smulₛₗ,four_first]
    rfl

def augmentation : (borel e C t).double.Augmentation (ambient ι κ k) (Kg e) where
  form := restrictForms e C t
  degree n x := by
    refine ⟨(eval_regular e C 0 0 n x).linear (⋀[k]^n (Dual k C.b)).subtype,fun p => ?_⟩
    rw [LayerV2.W_nat]
    exact (FormsV2.eval e p 0 n x).property
  overlap n x := by
    funext p
    have h (i : Fin 2) :
        (borel e C t).face i (restrictForms e C t n x) p =
          (FormsV2.eval e p 0 n x).val :=
      eval_pull e p (i.succAbove 0) 0 n x
    exact (h 0).trans (h 1).symm
  zero x := funext fun p =>
    Excess.contraction_zero ((borel e C t).c p) (FormsV2.eval e p 0 0 x).property
  comm n x := funext fun p => (congrArg Subtype.val (eval_δ e p 0 n x)).symm

theorem restrict_unit :
    (show (borel e C t).double.part 0 from (augmentation e C t).chain.f 0 (kgUnit e).val).val =
      (borel e C t).double.first (fun _ => 1) :=
  ((augmentation e C t).chain_val 0 (kgUnit e).val).trans
    (congrArg (borel e C t).double.first (funext fun p => eval_unit e p 0))

end
end Commuting.V2
