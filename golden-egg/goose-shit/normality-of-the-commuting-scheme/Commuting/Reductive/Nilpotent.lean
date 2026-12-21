import Commuting.Reductive.Spectral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-! Rational linear functionals reduce the trace test to a sum of
nonnegative rational numbers even when the base field is not ordered. -/
namespace Commuting.Cartan
open Module LinearMap
noncomputable section
variable {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V)

def liftRat (φ : Dual ℚ k) : k →+ k :=
  (algebraMap ℚ k).toAddMonoidHom.comp φ.toAddMonoidHom

omit [IsAlgClosed k] in
theorem square (φ : Dual ℚ k) (a : k) (n : ℕ) :
    φ (liftRat φ a * (a * (n:k))) = (n : ℚ) * (φ a)^2 := by
  change φ (algebraMap ℚ k (φ a) * _) = _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm a,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  ring

variable (h : ∀ φ : k →+ k, trace k _ (twist f φ ∘ₗ f) = 0)
include h

theorem zero_eigen (a : k) (ha : f.maxGenEigenspace a ≠ ⊥) : a = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ a).mp
  intro φ
  have he := congrArg φ (h (liftRat φ))
  rw [trace_twist,map_sum,map_zero] at he
  simp_rw [square] at he
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp he
  have hn : (finrank k (f.maxGenEigenspace a) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Submodule.one_le_finrank_iff.mpr ha))
  exact pow_eq_zero ((mul_eq_zero.mp (hp a ((finite f).mem_toFinset.mpr ha))).resolve_left hn)

theorem nilpotent : IsNilpotent f := by
  have ht : f.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← f.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun a => ?_
    by_cases hne : f.maxGenEigenspace a = ⊥
    · rw [hne]; exact bot_le
    rw [zero_eigen f h a hne]
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.genEigenspace_nat,
    zero_smul,sub_zero,LinearMap.ker_eq_top] at ht
  exact ⟨_,ht⟩
end
end Commuting.Cartan
