import Commuting.Dilations
open MvPolynomial
namespace Commuting
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L)

def scalePoly (u v : k) : Ambient ι k →ₐ[k] Ambient ι k :=
  aeval (fun i => C (Sum.elim (fun _ => u) (fun _ => v) i) * X i)

theorem eval_weight {σ I : Type*} [AddCommMonoid I]
    {w : σ → I} {i : I} {p : MvPolynomial σ k} (hp : IsWeightedHomogeneous w p i)
    (f : σ → k) (c : k)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d = i → (∏ s ∈ d.support, f s ^ d s) = c) :
    aeval (fun s => C (f s) * X s) p = C c * p := by
  rw [aeval_def]
  change eval₂ C _ p = _
  conv_rhs => rhs; rw [← eval₂_eta p]
  rw [eval₂_eq,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow,Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    h d (hp (mem_support_iff.mp hd))]
  ac_rfl

omit [Fintype ι] in
theorem scale_bi (u v : k) {p : Ambient ι k} {i : ℕ × ℕ}
    (hp : IsWeightedHomogeneous biweight p i) :
    scalePoly u v p = C (u^i.1 * v^i.2) * p := by
  refine eval_weight hp _ _ ?_
  intro d hd
  rw [← hd,Finsupp.weight_apply,Finsupp.sum,Prod.fst_sum,Prod.snd_sum,
    ← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  cases x <;> simp [biweight]

omit [Fintype ι] in
theorem scale_total (u : k) {p : Ambient ι k} {i : ℕ} (hp : IsHomogeneous p i) :
    scalePoly u u p = C (u^i) * p := by
  refine eval_weight hp _ _ ?_
  intro d hd
  rw [← hd,Finsupp.weight_apply,Finsupp.sum,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro x _
  cases x <;> simp

def scale (u v : k) : Coord e →ₐ[k] Coord e :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp (scalePoly u v)) (by
    suffices bracketIdeal e ≤ RingHom.ker ((Ideal.Quotient.mkₐ k (bracketIdeal e)).comp
        (scalePoly u v)) from fun _ hp => this hp
    rw [bracketIdeal,Ideal.span_le]
    rintro _ ⟨r,rfl⟩
    change Ideal.Quotient.mk (bracketIdeal e) (scalePoly u v (equation e r)) = 0
    rw [scale_bi _ _ (bihomogeneous e r),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)))

theorem scale_mk (u v : k) (p : Ambient ι k) :
    scale e u v (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (scalePoly u v p) := rfl

theorem scale_mul (u v w z : k) (a : Coord e) :
    scale e u v (scale e w z a) = scale e (u*w) (v*z) a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : (scalePoly u v).comp (scalePoly w z) =
      scalePoly (ι := ι) (u*w) (v*z) := by
    ext i
    cases i <;> simp [scalePoly,mul_assoc,mul_left_comm]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h p)

theorem scale_one (a : Coord e) : scale e 1 1 a = a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : scalePoly (ι := ι) (1 : k) 1 = AlgHom.id _ _ := by
    ext i
    cases i <;> simp [scalePoly]
  rw [scale_mk,h]; rfl

def dilation (u v : kˣ) : Coord e ≃ₐ[k] Coord e where
  __ := scale e u v
  invFun := scale e (↑(u⁻¹)) (↑(v⁻¹))
  left_inv x := by
    change scale e (↑(u⁻¹)) (↑(v⁻¹)) (scale e u v x) = x
    rw [scale_mul,Units.inv_mul,Units.inv_mul,scale_one]
  right_inv x := by
    change scale e u v (scale e (↑(u⁻¹)) (↑(v⁻¹)) x) = x
    rw [scale_mul,Units.mul_inv,Units.mul_inv,scale_one]

theorem dilation_bi (u v : kˣ) {i : ℕ × ℕ} {x : Coord e} (hx : x ∈ biPiece e i) :
    dilation e u v x = ((u : k)^i.1 * (v : k)^i.2) • x := by
  obtain ⟨p,hp,rfl⟩ := hx
  change Ideal.Quotient.mk _ (scalePoly (u : k) (v : k) p) = _
  rw [scale_bi _ _ (show IsWeightedHomogeneous biweight p i from hp),map_mul]
  rw [Algebra.smul_def]; rfl

theorem dilation_total (u : kˣ) {i : ℕ} {x : Coord e} (hx : x ∈ totalPiece e i) :
    dilation e u u x = ((u : k)^i) • x := by
  obtain ⟨p,hp,rfl⟩ := hx
  change Ideal.Quotient.mk _ (scalePoly (u : k) (u : k) p) = _
  rw [scale_total _ (show IsHomogeneous p i from hp),map_mul]
  rw [Algebra.smul_def]; rfl
end
end Commuting
