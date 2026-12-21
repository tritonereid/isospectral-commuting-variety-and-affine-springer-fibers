import Commuting.Action

namespace Commuting.OrbitData
noncomputable section
variable {k L G W : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Group G] [Group W] (P : OrbitData k L G)

/-- A Weyl representation with representatives in the group. No
multiplicative choice of representatives in the normalizer is required. -/
structure Representatives (W : Type*) [Group W] where
  ad_mul : ∀ (g h : G) (x : L), P.ad (g*h) x = P.ad g (P.ad h x)
  action : W →* (P.t ≃ₗ[k] P.t)
  realizes : ∀ w : W, ∃ g : G, ∀ a : P.t, P.ad g a = (action w a : L)

namespace Representatives
variable {P} (U : P.Representatives W)

def rep (w : W) := (U.realizes w).choose

theorem on_cartan (w : W) (g : G) (x : P.t) :
    P.ad (g * U.rep w) (U.action w⁻¹ x : P.t) = P.ad g x := by
  rw [U.ad_mul]
  have h : P.ad (U.rep w) (U.action w⁻¹ x : P.t) =
      (U.action w (U.action w⁻¹ x) : L) := (U.realizes w).choose_spec _
  rw [h,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

def reparam : Reparam P W where
  move w p := (p.1 * U.rep w, U.action w⁻¹ p.2.1, U.action w⁻¹ p.2.2)
  linear w := (U.action w⁻¹).toLinearMap
  identity a := by simp
  product w v a := by simp [mul_inv_rev]
  x w p := U.on_cartan w p.1 p.2.1
  y w p := U.on_cartan w p.1 p.2.2
  a _ _ := rfl
  b _ _ := rfl

end Representatives
end
end Commuting.OrbitData
