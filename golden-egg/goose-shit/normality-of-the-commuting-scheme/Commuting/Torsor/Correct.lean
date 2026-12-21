import Commuting.Torsor.Frame

/-! Correcting a linear lift across a square-zero ideal. The average
J(x) = Σ t(uᵢ x)t(vᵢ) satisfies J(x)J(y) = J(1)J(xy), without assuming
that the original linear lift t is unital. -/
namespace Commuting.Torsor.Frame
open Module
noncomputable section
variable {R S ι C : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
    (P : Frame R S ι) [CommRing C] [Algebra R C]

def product (a b : S →ₗ[R] C) : S →ₗ[R] S →ₗ[R] C where
  toFun x := (LinearMap.mul R C (a x)).comp b
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

theorem balanced (a b : S →ₗ[R] C) (x : S) :
    ∑ i, a (P.u i * x) * b (P.v i) = ∑ i, a (P.u i) * b (P.v i * x) :=
  P.balance (product a b) x

variable (t : S →ₗ[R] C)

def J : S →ₗ[R] C where
  toFun x := ∑ i, t (P.u i * x) * t (P.v i)
  map_add' x y := by simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

theorem J_one : P.J t 1 = ∑ i, t (P.u i) * t (P.v i) := by simp [J]

theorem J_right (x : S) : P.J t x = ∑ i, t (P.u i) * t (P.v i * x) := P.balanced t t x

theorem J_both (x y : S) : P.J t (x*y) = ∑ i, t (P.u i * x) * t (P.v i * y) := by
  let a := t.comp (LinearMap.mul R S x)
  have h := P.balanced a t y
  change (∑ i, t (x * (P.u i * y)) * t (P.v i)) =
    ∑ i, t (x * P.u i) * t (P.v i * y) at h
  simp_rw [← mul_assoc x _ y,mul_comm x (P.u _)] at h
  simpa only [J,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc] using h

variable (I : Ideal C) (hI : I^2 = ⊥)

include hI in
theorem nil {u v : C} (hu : Ideal.Quotient.mk I u = 0) (hv : Ideal.Quotient.mk I v = 0) :
    u * v = 0 := by
  have h := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hu)
    (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  rwa [← pow_two,hI,Ideal.mem_bot] at h

variable (f : S →ₐ[R] C ⧸ I) (h : ∀ x, Ideal.Quotient.mk I (t x) = f x)
include h

theorem J_lifts (x : S) : Ideal.Quotient.mk I (P.J t x) = f x := by
  change Ideal.Quotient.mk I (∑ i, t (P.u i * x) * t (P.v i)) = f x
  rw [map_sum]
  simp_rw [map_mul (Ideal.Quotient.mk I),h,← map_mul f]
  rw [← map_sum]
  have he : (∑ i, P.u i * x * P.v i) = x := by
    simp_rw [mul_right_comm _ x]
    rw [← Finset.sum_mul,P.unit,one_mul]
  rw [he]

include hI in
theorem defect (x y : S) :
    P.J t (x*y) - P.J t x * t y - t x * P.J t y + t x * t y * P.J t 1 = 0 := by
  rw [P.J_both,P.J_right t y,P.J_one]
  change _ - (∑ i, t (P.u i * x) * t (P.v i)) * t y - _ + _ = 0
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have h0 (v z : S) : Ideal.Quotient.mk I (t (v*z) - t v * t z) = 0 := by
    rw [map_sub,map_mul (Ideal.Quotient.mk I),h,h,h,map_mul,sub_self]
  have hn := nil I hI (h0 (P.u i) x) (h0 (P.v i) y)
  linear_combination hn

include hI in
theorem J_mul (x y : S) : P.J t x * P.J t y = P.J t 1 * P.J t (x*y) := by
  have h0 (v : S) : Ideal.Quotient.mk I (P.J t v - P.J t 1 * t v) = 0 := by
    rw [map_sub,map_mul,P.J_lifts t I f h,P.J_lifts t I f h,h,map_one,one_mul,sub_self]
  have h₁ := nil I hI (h0 x) (h0 y)
  have h₂ := P.defect t I hI f h x y
  linear_combination h₁ - P.J t 1 * h₂

end
end Commuting.Torsor.Frame
