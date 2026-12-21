import Commuting.Smooth.Adjust
import Commuting.Smooth.Retract
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The two affine charts of U in the short paper are smooth and normal,
as localizations of the actual scheme-theoretic coordinate ring. -/
namespace Commuting.Regular
open Module MvPolynomial LieAlgebra Algebra
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (b : Bool)

abbrev ambientOpen := Localization.Away (denom e b)
abbrev atChart := π e (denom e b)
abbrev chart := Localization.Away (atChart e b)
abbrev toChart := localize (π e) (denom e b)

omit [CharZero k] [HasCentralRadical k L] in
theorem denom_ne : denom e b ≠ 0 := fun h =>
  disc_ne e (base_inj b (h.trans (map_zero _).symm))

theorem sections : ∃ i : chart e b →ₐ[k] ambientOpen e b, ∀ a, toChart e b (i a) = a := by
  let h := loc k (atChart e b)
  let g := loc k (denom e b)
  have he : (toChart e b).comp g = h.comp (π e) := AlgHom.ext (localize_loc _ _)
  obtain ⟨s,hu,hs⟩ := adjust_lift e b (toChart e b) g h he (loc_unit _)
  exact split_local (π e) (denom e b) s hu (DFunLike.congr_fun hs)

theorem smooth : Smooth k (chart e b) := by
  haveI : Smooth k (Ambient ι k) := ⟨inferInstance,FinitePresentation.of_finiteType.mp inferInstance⟩
  haveI : Smooth (Ambient ι k) (ambientOpen e b) := Smooth.of_isLocalization_Away (denom e b)
  letI := Smooth.comp k (Ambient ι k) (ambientOpen e b)
  obtain ⟨s,hs⟩ := sections e b
  exact smooth_retract _ s hs

theorem normal : IsDomain (chart e b) ∧ IsIntegrallyClosed (chart e b) := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors (denom_ne e b)
  letI := IsLocalization.isDomain_of_le_nonZeroDivisors (ambientOpen e b) hm
  letI := isIntegrallyClosed_of_isLocalization (ambientOpen e b) _ hm
  obtain ⟨s,hs⟩ := sections e b
  exact normal_retract _ s hs

omit [CharZero k] [IsAlgClosed k] [HasCentralRadical k L] in
theorem chart_eval (x y : L) (h : ⁅x,y⁆ = 0) :
    point e x y h (atChart e b) = aeval (e.equivFun (if b then y else x)) (disc e) := by
  change pairEval e x y (denom e b) = _
  rw [denom_eval]
  congr 2
  cases b <;> ext i <;> simp [arg,coordinate,pairEval]

theorem covers {G : Type*} [Group G] {A : Flag.Adjoint k L G}
    (U : A.Affine) (E : A.Integrates) (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    (x y : L) (h : ⁅x,y⁆ = 0) :
    Flag.Chamber.OpenPair A H x y ↔ ∃ b, point e x y h (atChart e b) ≠ 0 := by
  simp only [Flag.Chamber.OpenPair,h,true_and,Bool.exists_bool,chart_eval,Bool.false_eq_true,
    if_false,if_true,regular_semisimple e U E H]
end
end Commuting.Regular
