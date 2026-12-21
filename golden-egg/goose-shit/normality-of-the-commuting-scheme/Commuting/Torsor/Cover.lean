import Commuting.Torsor.Etale
import Commuting.Torsor.Separation

/-! Orbit sums descend to the base and give a perfect pairing under
the freeness hypothesis. -/
namespace Commuting.Torsor
open Module
noncomputable section
variable {R S W : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group W]
    {σ : W →* (S ≃ₐ[R] S)}

structure Cover (σ : W →* (S ≃ₐ[R] S)) : Prop where
  injective : Function.Injective (algebraMap R S)
  fixed : ∀ b : S, (∀ w, σ w b = b) → ∃ a : R, algebraMap R S a = b
  free : Free σ

namespace Cover
variable [Fintype W] (D : Cover σ)

include D in
theorem orbit (b : S) : ∃ a : R, algebraMap R S a = ∑ w, σ w b := by
  apply D.fixed
  intro g
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w => by change _ = σ (g*w) b; rw [map_mul]; rfl

def tr : S →ₗ[R] R where
  toFun b := (D.orbit b).choose
  map_add' x y := by
    apply D.injective
    rw [map_add,(D.orbit _).choose_spec,(D.orbit _).choose_spec,(D.orbit _).choose_spec]
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    apply D.injective
    rw [RingHom.id_apply,smul_eq_mul,map_mul,(D.orbit _).choose_spec,(D.orbit _).choose_spec]
    simp only [Algebra.smul_def,map_mul,AlgEquiv.commutes,Finset.mul_sum]

theorem trace_eq (b : S) : algebraMap R S (D.tr b) = ∑ w, σ w b := (D.orbit b).choose_spec

variable [DecidableEq W] {ι : Type*} [Fintype ι] (u v : ι → S)
    (h : ∀ w, (∑ i, u i * σ w (v i)) = if w = 1 then 1 else 0)

include h in
omit [Fintype W] in
theorem reverse (w : W) :
    (∑ i, v i * σ w (u i)) = if w = 1 then 1 else 0 := by
  have e := congrArg (σ w) (h w⁻¹)
  rw [map_sum] at e
  calc
    _ = ∑ i, σ w (u i * σ w⁻¹ (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,mul_comm]
      have hx : σ w (σ w⁻¹ (v i)) = v i := by
        change (σ w * σ w⁻¹) (v i) = _
        rw [← map_mul,mul_inv_cancel,map_one]; rfl
      rw [hx]
    _ = _ := by rw [e]; split <;> simp_all

include h in
theorem expand (x : S) : ∑ i, D.tr (v i * x) • u i = x := by
  calc
    _ = ∑ i, ∑ w, u i * σ w (v i) * σ w x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def,D.trace_eq,Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [map_mul,mul_comm,mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,h]
      simp

def system : Frame R S ι where
  u := u
  v := v
  tr := D.tr
  left := D.expand u v h
  right := D.expand v u (reverse u v h)
  unit := by simpa using h 1

def pairs : Finset (S × S) := (expansion σ D.free).choose

def frame : Frame R S D.pairs :=
  D.system (fun i : D.pairs => i.val.1) (fun i => i.val.2) (expansion σ D.free).choose_spec

theorem orthogonal (w : W) :
    (∑ i, D.frame.u i * σ w (D.frame.v i)) = if w = 1 then 1 else 0 :=
  (expansion σ D.free).choose_spec w

include D in
omit [DecidableEq W] in
theorem finite : Module.Finite R S := by classical exact D.frame.finite

include D in
omit [DecidableEq W] in
theorem projective : Module.Projective R S := by classical exact D.frame.projective

include D in
omit [DecidableEq W] in
theorem perfect : Function.Bijective (TracePairing.pair D.tr) := by
  classical
  exact D.frame.perfect
end Cover
end
end Commuting.Torsor
