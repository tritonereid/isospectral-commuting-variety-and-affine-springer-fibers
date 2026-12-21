import Commuting.Flags.Conjugacy
import Commuting.Chevalley.Derivative

/-! Polynomial curves tangent to the adjoint orbit and to the Cartan. -/
namespace Commuting.Flag
open LieAlgebra Module Polynomial
noncomputable section
variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Group G]

namespace Adjoint
variable (A : Adjoint k L G)

def Integrates := ∀ (x : L) (hx : IsNilpotent (ad k L x)),
  ∃ g : G, ∀ y, A.act g y = expAd x hx y

theorem Integrates.positive {A : Adjoint k L G} (E : A.Integrates)
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]
    [LieModule.IsTriangularizable k H L] (C : Chamber H) :
    C.Exponentials A := fun x => E x (C.nil_ad x.property)

end Adjoint

def expLine (x y : L) (l : Dual k L) (n : ℕ) : k[X] :=
  ∑ i ∈ Finset.range (n+2), monomial i ((i.factorial : k)⁻¹ * l (((ad k L x)^i) y))

omit [CharZero k] in
theorem expLine_origin (x y : L) (l : Dual k L) (n : ℕ) :
    (expLine x y l n).eval 0 = l y := by
  simp [← coeff_zero_eq_eval_zero,expLine,finset_sum_coeff,coeff_monomial]

theorem expLine_tangent (x y : L) (l : Dual k L) (n : ℕ) :
    (derivative (expLine x y l n)).eval 0 = l ⁅x,y⁆ := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  have h : 1 < n + 2 := by omega
  simp [expLine,finset_sum_coeff,coeff_monomial,ad_apply,h]

omit [CharZero k] in
theorem scaled_nil (x : L) (h : IsNilpotent (ad k L x)) (s : k) :
    IsNilpotent (ad k L (s • x)) := by
  rw [LieHom.map_smul]
  exact h.smul _

theorem expLine_eval (x y : L) (l : Dual k L) {n : ℕ} (h : (ad k L x)^n = 0) (s : k) :
    (expLine x y l n).eval s = l (expAd (s • x) (scaled_nil x ⟨n,h⟩ s) y) := by
  have hn : (ad k L (s • x))^(n+2) = 0 := by
    rw [LieHom.map_smul,smul_pow,pow_add (ad k L x),h,zero_mul,smul_zero]
  rw [expAd_apply _ _ _ hn,map_sum,expLine,eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial,LieHom.map_smul,smul_pow,LinearMap.smul_apply,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc,mul_comm _ (s^i)]

namespace Chamber
variable {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)

def opposite : Chamber H where
  grade := -C.grade
  separates α := neg_ne_zero.mpr (C.separates α)

variable [FiniteDimensional k L] [LieModule.IsTriangularizable k H L]

include C in
omit [CharZero k] in
theorem root_nil {α : H → k} (hα : α ≠ 0) {x : L} (hx : x ∈ rootSpace H α) :
    IsNilpotent (ad k L x) := by
  by_cases hn : x = 0
  · rw [hn,LieHom.map_zero]; exact IsNilpotent.zero
  have hd := C.separates ⟨⟨α,root_of_ne H hx hn⟩,hα⟩
  change C.grade α ≠ 0 at hd
  rcases lt_or_gt_of_ne hd with h|h
  · exact C.opposite.nil_ad (C.opposite.mem (p := (0 < ·)) hx (neg_pos.mpr h))
  · exact C.nil_ad (C.mem (p := (0 < ·)) hx h)
end Chamber

open LieModule
variable (H : LieSubalgebra k L) [H.IsCartanSubalgebra] [FiniteDimensional k L]

open scoped Classical in
def productLine (a b : H) : k[X] :=
  letI := Fintype.ofFinite (Roots H)
  ∏ α : Roots H, (C (α.val a) + X * C (α.val b))

omit [CharZero k] in
theorem productLine_nonzero (a b : H) (ha : Regular H a) : productLine H a b ≠ 0 := by
  classical
  letI := Fintype.ofFinite (Roots H)
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro α _ he
  have e := congrArg (eval 0) he
  exact ha α (by simpa using e)

theorem productLine_regular (a b : H) (s : k) (h : (productLine H a b).eval s ≠ 0) :
    Regular H (a + s • b) := by
  classical
  letI := Fintype.ofFinite (Roots H)
  rw [productLine,eval_prod] at h
  intro α
  change Weight.toLinear k H L α.val (a + s • b) ≠ 0
  rw [map_add,map_smul,smul_eq_mul]
  simpa only [eval_add,eval_C,eval_mul,eval_X] using
    (Finset.prod_ne_zero_iff.mp h α (Finset.mem_univ _))

theorem cartan_line (a b : H) (ha : Regular H a) (p : k[X])
    (h : ∀ s, Regular H (a + s • b) → p.eval s = 0) : p = 0 := by
  have he : productLine H a b * p = 0 := by
    apply Polynomial.funext
    intro s
    rw [eval_mul,eval_zero]
    by_cases hs : (productLine H a b).eval s = 0
    · rw [hs,zero_mul]
    · rw [h s (productLine_regular H a b s hs),mul_zero]
  exact (mul_eq_zero.mp he).resolve_left (productLine_nonzero H a b ha)

end
end Commuting.Flag
