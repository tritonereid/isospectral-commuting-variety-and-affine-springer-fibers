import Commuting.GlobalDual.Operators
import Commuting.Reduction

/-! Passing from the two marking operators to every function in the
isospectral coordinate algebra, at a fixed point of the flag. -/
namespace Commuting.GlobalDual
open CategoryTheory Module
noncomputable section
universe u
variable {k L ι G T V : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    (O : OrbitData k L G) (p : O.Param)
    [CommRing T] [Algebra (Ambient ι k) T] [Algebra (O.imageRing e) T]
attribute [local instance] Paper.ambientImage
variable [IsScalarTower (Ambient ι k) (O.imageRing e) T]
    [AddCommGroup V] [Module k V] {ρ : Restriction e Y}
    {j : V →ₗ[k] L} {r d : ℕ}
    (P : Y ⟶ dual Y d) (J : Y.homology 0 ≃ₗ[Ambient ι k] T)
    (q : Evaluation ρ (pairEval e (O.first p) (O.second p)).toRingHom j r)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem all_operators
    (hl : ∀ ℓ : Dual k O.t,
      Operator P J q (algebraMap (O.imageRing e) T (O.leftForm e ℓ)) (ℓ p.2.1))
    (hr : ∀ ℓ : Dual k O.t,
      Operator P J q (algebraMap (O.imageRing e) T (O.rightForm e ℓ)) (ℓ p.2.2))
    (f : O.imageRing e) :
    Operator P J q (algebraMap (O.imageRing e) T f) (f.val p) := by
  let Q : O.imageRing e → Prop := fun f => Operator P J q (algebraMap _ T f) (f.val p)
  have ha (z : Coord e) : Q (O.projection e z) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Operator P J q (algebraMap _ T (algebraMap (Ambient ι k) (O.imageRing e) a))
      ((pairEval e (O.first p) (O.second p)).toRingHom a)
    rw [← IsScalarTower.algebraMap_apply (Ambient ι k) (O.imageRing e) T]
    exact Operator.scalar P J q _
  change Q f
  obtain ⟨f,hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ((⟨z,rfl⟩|⟨ℓ,rfl⟩)|⟨ℓ,rfl⟩)
    · exact ha z
    · exact hl ℓ
    · exact hr ℓ
  | algebraMap c =>
    change Q (algebraMap k (O.imageRing e) c)
    rw [← O.projection_constant]
    exact ha _
  | add x y hx hy ihx ihy =>
    change Operator P J q (algebraMap _ T ((⟨x,hx⟩ : O.imageRing e) + ⟨y,hy⟩)) (x p + y p)
    rw [map_add]
    exact Operator.add ihx ihy
  | mul x y hx hy ihx ihy =>
    change Operator P J q (algebraMap _ T ((⟨x,hx⟩ : O.imageRing e) * ⟨y,hy⟩)) (x p * y p)
    rw [map_mul]
    exact Operator.mul ihx ihy

end
end Commuting.GlobalDual
