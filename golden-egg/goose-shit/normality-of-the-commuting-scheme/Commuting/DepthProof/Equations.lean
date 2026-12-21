import Commuting.DepthProof.Graded

/-! Polynomial-valued linear Koszul equations, before imposing
surjectivity. These allow intermediate stages of a derived base change. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra MvPolynomial
noncomputable section
universe u
variable {A I M : Type u} [CommRing A] [AddCommGroup M] [Module A M]

def times (n : ℕ) (f : Pol A I) : Module.End A (V A I M n) :=
  TensorProduct.map (LinearMap.mul A _ f) LinearMap.id

theorem times_pure (n : ℕ) (f g : Pol A I) (w : ⋀[A]^n M) :
    times n f (g ⊗ₜ[A] w) = (f*g) ⊗ₜ[A] w := by
  rw [times,TensorProduct.map_tmul]
  rfl

theorem times_comp (n : ℕ) (f g : Pol A I) (w : V A I M n) :
    times n f (times n g w) = times n (f*g) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul h w => rw [times_pure,times_pure,times_pure,mul_assoc]

variable [Fintype I] (m : I → Dual A M)

def linear (v : M) : Pol A I := ∑ i, C (m i v) * X i

def boundary (n : ℕ) : V A I M (n+1) →ₗ[A] V A I M n :=
  ∑ i, TensorProduct.map (LinearMap.mul A _ (X i)) (differential (m i) n)

theorem boundary_pure (n : ℕ) (f : Pol A I) (x : ⋀[A]^(n+1) M) :
    boundary m n (f ⊗ₜ[A] x) = ∑ i, (X i * f) ⊗ₜ[A] differential (m i) n x := by
  simp only [boundary,LinearMap.sum_apply,TensorProduct.map_tmul]
  rfl

omit [Fintype I] in
theorem transfer (r : A) (f : Pol A I) (x : M) :
    f ⊗ₜ[A] (r • x) = (C r * f) ⊗ₜ[A] x := by
  rw [← TensorProduct.smul_tmul,Algebra.smul_def]
  rfl

theorem Family.d_generator (P : Family A I M) (f : Pol A I) (v : M) :
    P.d (f ⊗ₜ[A] ι A v) = (linear P.coord v * f) ⊗ₜ[A] (1 : ExteriorAlgebra A M) := by
  rw [Family.d_apply,linear,Finset.sum_mul,TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Family.step_pure,contraction,CliffordAlgebra.contractLeft_ι,mul_assoc]
  rw [← transfer _ _ (1 : ExteriorAlgebra A M),Algebra.smul_def,mul_one]

end
end Commuting.Excess
