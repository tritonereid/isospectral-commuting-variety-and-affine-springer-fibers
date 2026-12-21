import Commuting.Richardson.Tangent

/-! Every affine line in the scheme through a generic point stays in
that component. Its velocity is realized by a derivation. -/
namespace Commuting.Richardson
open MvPolynomial Module
noncomputable section
universe u
variable {k K σ ι : Type u} [Field k] [Field K] [Algebra k K]
    (a v : σ → K)

def line (i : σ) := Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)

theorem along (p : MvPolynomial σ k) (t : K) :
    (aeval (line a v) p).eval t = aeval (a + t • v) p := by
  have he : ((Polynomial.aeval t).restrictScalars k).comp (aeval (line a v)) =
      (aeval (a + t • v) : MvPolynomial σ k →ₐ[k] K) := by
    apply algHom_ext
    intro i
    simp [line]; ring
  simpa using DFunLike.congr_fun he p

variable [Fintype σ]

theorem velocity (p : MvPolynomial σ k) :
    (Polynomial.derivative (aeval (line a v) p)).eval 0 = directional a k v p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    change _ = grad a (C r) ⬝ᵥ _
    rw [aeval_C,grad_C,zero_dotProduct]
    simp
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hp,along,along,directional_mul,directional_X,aeval_X,aeval_X,
      zero_smul,add_zero]
    simp [line]; ring

variable {a v} {g : ι → MvPolynomial σ k} [Infinite K]
theorem line_lift (h : Generic a g) (hr : Realizes a k)
    (hv : ∀ t : K, ∀ i, aeval (a + t • v) (g i) = 0) :
    ∃ d : Derivation k K K, values a k d = v := by
  let f : MvPolynomial σ k →ₐ[k] Polynomial K := aeval (line a v)
  have hg : Ideal.span (Set.range g) ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    apply Polynomial.funext
    intro t
    exact (along a v _ _).trans ((hv t i).trans Polynomial.eval_zero.symm)
  have le : RingHom.ker f ≤ RingHom.ker (aeval a : MvPolynomial σ k →ₐ[k] K) := by
    intro p hp
    change aeval (line a v) p = 0 at hp
    have he := along a v p 0
    rw [hp,Polynomial.eval_zero,zero_smul,add_zero] at he
    exact he.symm
  apply hr
  intro p hp
  have he : aeval (line a v) p = 0 := h.2 ⟨RingHom.ker_isPrime f,hg⟩ le hp
  rw [← velocity,he,map_zero,Polynomial.eval_zero]
end
end Commuting.Richardson
