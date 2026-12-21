import Commuting.Roots.Adjoint

/-! Exponentiating a nilpotent adjoint endomorphism. The congruence
modulo a stable subspace keeps the first two terms of the finite sum. -/
namespace Commuting.Flag
open LieAlgebra Module
noncomputable section
variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

def rational (k L : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] :
    LieAlgebra ℚ L where
  toModule := Module.compHom L (algebraMap ℚ k)
  lie_smul t x y := lie_smul (algebraMap ℚ k t) x y

def expAd (x : L) (h : IsNilpotent (ad k L x)) : L ≃ₗ⁅k⁆ L :=
  letI := rational k L
  (LieDerivation.ad k L x).exp (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact h)

theorem expAd_apply (x : L) (h : IsNilpotent (ad k L x)) (y : L)
    {n : ℕ} (hn : ad k L x ^ n = 0) :
    expAd x h y = ∑ i ∈ Finset.range n, (i.factorial : k)⁻¹ • ((ad k L x)^i) y := by
  letI := rational k L
  simp only [expAd,LieDerivation.exp_map_apply,LieDerivation.coe_ad_apply_eq_ad_apply]
  rw [IsNilpotent.exp_eq_sum hn,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul k,Rat.cast_inv,Rat.cast_natCast,LinearMap.smul_apply]

theorem expAd_mod (x : L) (h : IsNilpotent (ad k L x)) (y : L)
    (U : Submodule k L) (stable : ∀ z ∈ U, ⁅x,z⁆ ∈ U) (second : ⁅x,⁅x,y⁆⁆ ∈ U) :
    expAd x h y - (y + ⁅x,y⁆) ∈ U := by
  obtain ⟨m,hm⟩ := h
  have hn : ad k L x ^ (2+m) = 0 := pow_eq_zero_of_le (Nat.le_add_left m _) hm
  rw [expAd_apply x ⟨m,hm⟩ y hn,Finset.sum_range_add]
  have hf :
      ∑ i ∈ Finset.range 2, (i.factorial : k)⁻¹ • ((ad k L x)^i) y = y + ⁅x,y⁆ := by
    simp [Finset.sum_range_succ,ad_apply]
  rw [hf,add_sub_cancel_left]
  refine Submodule.sum_mem U fun i hi => U.smul_mem _ ?_
  clear hi
  induction i with
  | zero => simpa [pow_two,ad_apply] using second
  | succ i ih =>
    rw [← Nat.add_assoc,pow_succ',Module.End.mul_apply,ad_apply]
    exact stable _ ih

end
end Commuting.Flag
