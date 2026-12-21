import Commuting.Torsor.Cover

/-! The split cover after base change. The map on pure tensors is
a ⊗ b ↦ (a·w(b)) and the trace becomes the sum of the components. -/
namespace Commuting.Torsor
open Module TensorProduct
noncomputable section
universe u
variable {R S : Type u} {W : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group W]
    (σ : W →* (S ≃ₐ[R] S))

def canonical : S ⊗[R] S →ₐ[S] (W → S) := Pi.algHom S (fun _ => S) (component σ)

theorem canonical_tmul (a b : S) (w : W) : canonical σ (a ⊗ₜ[R] b) w = a * σ w b := rfl

namespace Cover
variable {σ} [Fintype W] (D : Cover σ)

include D in
theorem finite_etale [IsNoetherianRing R] :
    Module.Finite R S ∧ Algebra.Etale R S ∧ Module.Projective R S := by
  classical
  exact ⟨D.finite,D.frame.etale,D.projective⟩

theorem trace_splits (b : S) :
    algebraMap R S (D.tr b) = Algebra.trace S (W → S) (canonical σ (1 ⊗ₜ[R] b)) := by
  classical
  rw [D.trace_eq,TracePairing.splitTrace_eq]
  apply Finset.sum_congr rfl
  intro w _
  rw [canonical_tmul,one_mul]

variable [DecidableEq W]

def unrotate (h : W → S) : S ⊗[R] S :=
  ∑ i, (∑ w, h w * σ w (D.frame.v i)) ⊗ₜ[R] D.frame.u i

theorem recover (z : S ⊗[R] S) : D.unrotate (canonical σ z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp [unrotate]
  | tmul a b =>
    unfold unrotate
    conv_rhs => rw [← D.frame.left b,tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_tmul]
    congr 1
    change _ = D.tr (D.frame.v i * b) • a
    rw [Algebra.smul_def,D.trace_eq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    rw [canonical_tmul,map_mul]
    ring
  | add x y hx hy =>
    rw [map_add]
    conv_rhs => rw [← hx,← hy]
    simp only [unrotate,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_tmul]

theorem kronecker (w j : W) :
    ∑ i, σ w (D.frame.v i) * σ j (D.frame.u i) = if w = j then 1 else 0 := by
  calc
    _ = σ j (∑ i, D.frame.u i * σ (j⁻¹*w) (D.frame.v i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,mul_comm]
      have he (s : S) : σ j (σ (j⁻¹*w) s) = σ w s := by
        change (σ j * σ (j⁻¹*w)) s = _
        rw [← map_mul,mul_inv_cancel_left]
      rw [he]
    _ = _ := by
      simp only [D.orthogonal,inv_mul_eq_one]
      by_cases h : w = j
      · simp [h]
      · simp [h,Ne.symm h]

theorem recover_tuple (h : W → S) : canonical σ (D.unrotate h) = h := by
  funext j
  change component σ j _ = _
  unfold unrotate
  rw [map_sum]
  simp only [component_tmul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,D.kronecker]
  simp

def split : S ⊗[R] S ≃ₐ[S] (W → S) :=
  AlgEquiv.ofBijective (canonical σ)
    ⟨Function.LeftInverse.injective D.recover,Function.RightInverse.surjective D.recover_tuple⟩

theorem split_apply (a b : S) (w : W) : D.split (a ⊗ₜ[R] b) w = a * σ w b := rfl

end Cover
end
end Commuting.Torsor
