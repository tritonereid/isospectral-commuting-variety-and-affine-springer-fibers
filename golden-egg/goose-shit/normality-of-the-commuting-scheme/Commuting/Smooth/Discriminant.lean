import Commuting.Smooth.Criterion
import Commuting.Richardson.Lie.Matrix

/-! Dividing the universal adjoint characteristic polynomial by its
generic power of X. The rank coefficient defines the required open. -/
namespace Commuting.Regular
open Module LieAlgebra MvPolynomial
noncomputable section
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L)

abbrev Base (ι k : Type*) [Field k] := MvPolynomial ι k

def disc [FiniteDimensional k L] : Base ι k :=
  (Flag.equation e).coeff (LieAlgebra.rank k L)

omit [DecidableEq ι] in
theorem polynomial_ext [Infinite k] (p q : Base ι k)
    (h : ∀ x : L, aeval (e.equivFun x) p = aeval (e.equivFun x) q) : p = q := by
  apply MvPolynomial.funext
  intro z
  obtain ⟨x,rfl⟩ := e.equivFun.surjective z
  exact h x

variable [FiniteDimensional k L]

theorem specialize (x : L) (n : ℕ) :
    aeval (e.equivFun x) ((Flag.equation e).coeff n) = (ad k L x).charpoly.coeff n :=
  ((Polynomial.coeff_map _ _).symm.trans
    (congrArg (fun p : Polynomial k => p.coeff n) (Flag.equation_eval e x)))

theorem is_regular (x : L) :
    aeval (e.equivFun x) (disc e) ≠ 0 ↔ LieAlgebra.IsRegular k x := by
  rw [disc,specialize,LieAlgebra.isRegular_def]

variable [Infinite k]

theorem disc_ne : disc e ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_isRegular k L
  exact fun h => (is_regular e x).mpr hx (by rw [h,map_zero])

theorem test (p : Base ι k)
    (h : ∀ x : L, LieAlgebra.IsRegular k x → aeval (e.equivFun x) p = 0) : p = 0 := by
  have hz : disc e * p = 0 := by
    apply polynomial_ext e
    intro x
    rw [map_mul,map_zero]
    by_cases hx : LieAlgebra.IsRegular k x
    · rw [h x hx,mul_zero]
    · rw [← is_regular e x,not_ne_iff] at hx
      rw [hx,zero_mul]
  exact (mul_eq_zero.mp hz).resolve_left (disc_ne e)

theorem divisible : Polynomial.X ^ LieAlgebra.rank k L ∣ Flag.equation e := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  apply polynomial_ext e
  intro x
  rw [specialize,map_zero]
  exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    (hn.trans_le (rank_le_natTrailingDegree_charpoly_ad k x))

def residual := (divisible e).choose

theorem factor : Flag.equation e = Polynomial.X ^ LieAlgebra.rank k L * residual e :=
  (divisible e).choose_spec

theorem residual_zero : (residual e).coeff 0 = disc e := by
  rw [disc,factor,Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]

omit [Infinite k] in
theorem regular_semisimple [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]
    [Group G] {A : Flag.Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra] (x : L) :
    aeval (e.equivFun x) (disc e) ≠ 0 ↔ Flag.Chamber.RegularSemisimple A H x :=
  (is_regular e x).trans (criterion U E H x).symm

end
end Commuting.Regular
