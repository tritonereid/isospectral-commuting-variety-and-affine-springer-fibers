import Commuting.GlobalDual.BorelTrace
import Commuting.GlobalDual.MarkedTop

/-! The common filtration and the two actions of Cartan coordinates
on the original complexes of sections. The projective models, their
restriction, and their comparison of duals do not enter these data. -/
namespace Commuting.Inner
open CategoryTheory HomologicalComplex Module LieAlgebra Flag GlobalDual Ginzburg.Parameter
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (C : Chamber H) {X Y N : Koszul.Complex (Ambient ι k)}
    {T : Type u} [CommRing T] [Algebra (Ambient ι k) T]
    [Algebra ((data H).imageRing e) T] (F : FlagFiltration N)
    (J : N.homology 0 ≅ ModuleCat.of (Ambient ι k) T)

attribute [local instance] Paper.viaPullback Paper.ambientImage domain HasDerivedCategory.standard
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1900000

structure MarkedFlag where
  rank : F.rank = finrank k H
  layers : Layers F
  forms : BorelForms e C (F.J 0)
  left : Dual k H → (N ⟶ N)
  right : Dual k H → (N ⟶ N)
  left_top : ∀ ℓ, layers.Preserves (left ℓ) (forms.left ℓ)
  right_top : ∀ ℓ, layers.Preserves (right ℓ) (forms.right ℓ)
  left_value : ∀ ℓ, Multiplies J.toLinearEquiv (left ℓ) (algebraMap _ T ((data H).leftForm e ℓ))
  right_value : ∀ ℓ, Multiplies J.toLinearEquiv (right ℓ) (algebraMap _ T ((data H).rightForm e ℓ))

namespace MarkedFlag
variable {e C F J} (M : MarkedFlag e C F J) [IsScalarTower (Ambient ι k) ((data H).imageRing e) T]
    (x : X ⟶ N) [QuasiIso x] (hx : KProj X)
    (y : Y ⟶ F.J 0) [QuasiIso y] (hy : KProj Y)
    (hp : GlobalDual.Perfect Y)
    (P : X ⟶ dual X (Fintype.card ι - LieAlgebra.rank k L)) [QuasiIso P]
    (h : Positive (dual X (Fintype.card ι - LieAlgebra.rank k L)))
    (K : T ≃ₐ[(data H).imageRing e] Xnorm e H)

include M in
omit [IsScalarTower (Ambient ι k) ((data H).imageRing e) T] in
theorem degree : Fintype.card ι - LieAlgebra.rank k L + F.rank = Fintype.card ι := by
  rw [M.rank,← Regular.dim_cartan (affine k L) (integrates k L) H]
  have hle : finrank k H ≤ finrank k L := H.toSubmodule.finrank_le
  rw [finrank_eq_card_basis e] at hle
  exact Nat.sub_add_cancel hle

def Compatible : Prop :=
  (∀ ℓ (u : X ⟶ X), Homotopy (u ≫ x) (x ≫ M.left ℓ) → GlobalDual.Adjoint P u) ∧
  (∀ ℓ (u : X ⟶ X), Homotopy (u ≫ x) (x ≫ M.right ℓ) → GlobalDual.Adjoint P u)

def transpose : Xnorm e H →ₗ[Coord e] Coord e :=
  let b := M.forms.lift y hp hy.bounded
  let V := GlobalDual.comparison M.layers x hx y hy P h M.degree J.toLinearEquiv
  b.forms.trace V K

theorem detected (hc : M.Compatible x P) :
    Detected e H (M.transpose x hx y hy hp P h K) := by
  let b := M.forms.lift y hp hy.bounded
  let V := GlobalDual.comparison M.layers x hx y hy P h M.degree J.toLinearEquiv
  apply b.forms.detected V K hp (M.layers.positive x hx y hy h M.degree hp)
  · intro ℓ
    exact comparison_acts M.layers x hx y hy P h M.degree J.toLinearEquiv
      (b.left ℓ) (M.left_top ℓ) (M.left_value ℓ) (hc.1 ℓ)
  · intro ℓ
    exact comparison_acts M.layers x hx y hy P h M.degree J.toLinearEquiv
      (b.right ℓ) (M.right_top ℓ) (M.right_value ℓ) (hc.2 ℓ)

end MarkedFlag
end
end Commuting.Inner
