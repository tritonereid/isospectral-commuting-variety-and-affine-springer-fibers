import Mathlib.Algebra.Lie.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MvPolynomial
namespace Commuting
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
variable (e : Module.Basis ι k L)

abbrev Ambient (ι k : Type*) [Field k] := MvPolynomial (ι ⊕ ι) k

/-- The coefficients of the universal bracket in a basis. -/
def equation (r : ι) : Ambient ι k :=
  ∑ i, ∑ j, C (e.repr ⁅e i, e j⁆ r) * (X (.inl i) * X (.inr j))

def bracketIdeal : Ideal (Ambient ι k) := Ideal.span (Set.range (equation e))

/-- No radical is taken here. -/
abbrev Coord := Ambient ι k ⧸ bracketIdeal e

def dMinusOne : (ι → Ambient ι k) →ₗ[Ambient ι k] Ambient ι k :=
  Fintype.linearCombination _ (equation e)

theorem boundaries : LinearMap.range (dMinusOne e) = bracketIdeal e :=
  Fintype.range_linearCombination _ _

theorem homogeneous (r : ι) : (equation e r).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ ?_
  intro i _
  refine IsHomogeneous.sum _ _ _ ?_
  intro j _
  exact ((isHomogeneous_X k (Sum.inl i : ι ⊕ ι)).mul (isHomogeneous_X k (Sum.inr j : ι ⊕ ι))).C_mul _

def pairEval (x y : L) : Ambient ι k →ₐ[k] k :=
  aeval (Sum.elim (fun i => e.repr x i) (fun i => e.repr y i))

theorem equation_eval (x y : L) (r : ι) :
    pairEval e x y (equation e r) = e.repr ⁅x,y⁆ r := by
  have idxy : ⁅x,y⁆ = ∑ i, ∑ j, (e.repr x i * e.repr y j) • ⁅e i,e j⁆ := by
    conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [sum_lie_sum, smul_lie, lie_smul, smul_smul, mul_comm]
  rw [idxy]
  simp [pairEval, equation, Finsupp.finset_sum_apply, mul_comm]

theorem factors_iff (x y : L) :
    bracketIdeal e ≤ RingHom.ker (pairEval e x y) ↔ ⁅x,y⁆ = 0 := by
  rw [bracketIdeal, Ideal.span_le]
  constructor
  · intro h
    apply e.repr.injective
    ext r
    rw [map_zero, Finsupp.zero_apply, ← equation_eval]
    exact h (Set.mem_range_self r)
  · rintro h _ ⟨r,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, equation_eval, h, map_zero, Finsupp.zero_apply]

def point (x y : L) (h : ⁅x,y⁆ = 0) : Coord e →+* k :=
  Ideal.Quotient.lift _ (pairEval e x y).toRingHom ((factors_iff e x y).mpr h)

@[simp] theorem point_mk (x y : L) (h : ⁅x,y⁆ = 0) (p : Ambient ι k) :
    point e x y h (Ideal.Quotient.mk _ p) = pairEval e x y p := rfl

/-- An abelian Lie algebra has no bracket equations. -/
theorem abelian_ideal (h : ∀ x y : L, ⁅x,y⁆ = 0) : bracketIdeal e = ⊥ := by
  apply bot_unique
  rw [bracketIdeal, Ideal.span_le]
  rintro _ ⟨r,rfl⟩
  simp [equation, h]

def abelianEquiv (h : ∀ x y : L, ⁅x,y⁆ = 0) : Coord e ≃+* Ambient ι k :=
  (Ideal.quotEquivOfEq (abelian_ideal e h)).trans (RingEquiv.quotientBot _)
end
end Commuting
