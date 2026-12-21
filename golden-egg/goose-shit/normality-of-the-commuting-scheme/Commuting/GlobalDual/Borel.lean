import Commuting.GlobalDual.Fibre
import Commuting.GlobalDual.Directions
import Commuting.Inner.Theorem
import Commuting.Roots.Projection

/-! The restriction map, marking operators and ordinary evaluations
on the complex of sections. The model can be infinite over the base.
All these data pass to a bounded above projective replacement. -/
namespace Commuting.Inner
open CategoryTheory LieAlgebra Module Flag GlobalDual
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (C : Chamber H) (B : Koszul.Complex (Ambient ι k))

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1400000

structure BorelForms where
  rho : Kg e ⟶ B
  left : Dual k H → (B ⟶ B)
  right : Dual k H → (B ⟶ B)
  evaluate : ∀ (g : adjoint k L) (a b : H), Flag.Regular H a ∨ Flag.Regular H b →
    ∃ q : Evaluation (asRestriction rho)
        (pairEval e ((data H).ad g a) ((data H).ad g b)).toRingHom
        (inclusion ((data H).ad g) C.b) (finrank k H),
      (∀ ℓ, q.Eigen (left ℓ) (ℓ a)) ∧ (∀ ℓ, q.Eigen (right ℓ) (ℓ b))

namespace BorelForms
variable {e C B} {Y : Koszul.Complex (Ambient ι k)}
    (b : BorelForms e C B) (y : Y ⟶ B)

structure Lift where
  forms : BorelForms e C Y
  rho : Homotopy (forms.rho ≫ y) b.rho
  left : ∀ ℓ, Homotopy (forms.left ℓ ≫ y) (y ≫ b.left ℓ)
  right : ∀ ℓ, Homotopy (forms.right ℓ ≫ y) (y ≫ b.right ℓ)

def lift [QuasiIso y] (hp : GlobalDual.Perfect Y)
    (hb : ∃ m : ℤ, ∀ i : ℤ, m ≤ i → Subsingleton (Y.X i)) : b.Lift y := by
  let f := (lift_bracket y b.rho).choose
  let hf : Homotopy (f ≫ y) b.rho := (lift_bracket y b.rho).choose_spec.some
  let L := fun ℓ => (lift_homotopy hp.projective hb y (y ≫ b.left ℓ)).choose
  let R := fun ℓ => (lift_homotopy hp.projective hb y (y ≫ b.right ℓ)).choose
  let hL : ∀ ℓ, Homotopy (L ℓ ≫ y) (y ≫ b.left ℓ) :=
    fun ℓ => (lift_homotopy hp.projective hb y (y ≫ b.left ℓ)).choose_spec.some
  let hR : ∀ ℓ, Homotopy (R ℓ ≫ y) (y ≫ b.right ℓ) :=
    fun ℓ => (lift_homotopy hp.projective hb y (y ≫ b.right ℓ)).choose_spec.some
  refine ⟨⟨f,L,R,?_⟩,hf,hL,hR⟩
  intro g x z h
  obtain ⟨q,hq,hr⟩ := b.evaluate g x z h
  let φ := (pairEval e ((data H).ad g x) ((data H).ad g z)).toRingHom
  have hs : Function.Surjective φ :=
    fun c => ⟨MvPolynomial.C c,by change pairEval e _ _ _ = c; simp [pairEval]⟩
  have hφ : bracketIdeal e ≤ RingHom.ker φ := by
    intro a ha
    change Commuting.point e _ _ ((data H).commute (g,x,z)) (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  exact ⟨Evaluation.replace hs hφ hf q,
    fun ℓ => Evaluation.replace_eigen hs hφ hf q hp (hL ℓ) (hq ℓ),
    fun ℓ => Evaluation.replace_eigen hs hφ hf q hp (hR ℓ) (hr ℓ)⟩

end BorelForms
end
end Commuting.Inner
