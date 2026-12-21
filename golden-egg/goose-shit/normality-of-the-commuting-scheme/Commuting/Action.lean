import Commuting.Weyl

namespace Commuting.OrbitData
noncomputable section
variable {k L G ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Module.Basis ι k L) {P : OrbitData k L G}
    {W : Type*} [Group W]

/-- Pullback on the parameters for the diagonal Weyl action. -/
structure Reparam (P : OrbitData k L G) (W : Type*) [Group W] where
  move : W → P.Param → P.Param
  linear : W → P.t →ₗ[k] P.t
  identity : ∀ a, linear 1 a = a
  product : ∀ w v a, linear (w*v) a = linear v (linear w a)
  x : ∀ w p, P.first (move w p) = P.first p
  y : ∀ w p, P.second (move w p) = P.second p
  a : ∀ w p, (move w p).2.1 = linear w p.2.1
  b : ∀ w p, (move w p).2.2 = linear w p.2.2

namespace Reparam
variable (S : Reparam P W)
theorem fixed (w : W) (z : Coord e) :
    (P.simultaneous e z) ∘ S.move w = P.simultaneous e z := by
  funext p
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  change pairEval e (P.first (S.move w p)) (P.second (S.move w p)) r = _
  rw [S.x,S.y]
  rfl

theorem stable (w : W) (z : P.Param → k) (hz : z ∈ P.imageRing e) :
    z ∘ S.move w ∈ P.imageRing e := by
  induction hz using Algebra.adjoin_induction with
  | mem r hr =>
    apply Algebra.subset_adjoin
    rcases hr with ((⟨r,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩)
    · exact Or.inl (Or.inl ⟨r,(S.fixed e w r).symm⟩)
    · exact Or.inl (Or.inr ⟨f.comp (S.linear w),funext fun p => congrArg f (S.a w p).symm⟩)
    · exact Or.inr ⟨f.comp (S.linear w),funext fun p => congrArg f (S.b w p).symm⟩
  | algebraMap c => exact (P.imageRing e).algebraMap_mem c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

def act (w : W) (z : P.imageRing e) : P.imageRing e :=
  ⟨_,S.stable e w z z.property⟩

/-- Polynomial functions on the image see the four displayed
coordinates only, so choices of normalizer representatives do not matter. -/
theorem coordinate_ext (z : P.imageRing e) (p q : P.Param)
    (hx : P.first p = P.first q) (hy : P.second p = P.second q)
    (ha : p.2.1 = q.2.1) (hb : p.2.2 = q.2.2) : z.val p = z.val q := by
  obtain ⟨z,hz⟩ := z
  change z p = z q
  induction hz using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ((⟨r,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩)
    · obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
      change pairEval e (P.first p) (P.second p) r = pairEval e (P.first q) (P.second q) r
      rw [hx,hy]
    · exact congrArg f ha
    · exact congrArg f hb
  | algebraMap c => rfl
  | add x y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
  | mul x y _ _ hx hy => exact congrArg₂ (· * ·) hx hy

theorem act_mul (w v : W) (z : P.imageRing e) :
    S.act e w (S.act e v z) = S.act e (w*v) z := by
  apply Subtype.ext
  funext p
  exact coordinate_ext e z (S.move v (S.move w p)) (S.move (w*v) p)
    (by rw [S.x,S.x,S.x]) (by rw [S.y,S.y,S.y])
    (by rw [S.a,S.a,S.a,S.product]) (by rw [S.b,S.b,S.b,S.product])

theorem act_one (z : P.imageRing e) : S.act e 1 z = z := by
  apply Subtype.ext
  funext p
  exact coordinate_ext e z (S.move 1 p) p (S.x _ _) (S.y _ _)
    (by rw [S.a,S.identity]) (by rw [S.b,S.identity])

def action : W →* (P.imageRing e ≃+* P.imageRing e) where
  toFun w := {
    toFun := S.act e w
    invFun := S.act e w⁻¹
    left_inv := fun x => by rw [S.act_mul,inv_mul_cancel,S.act_one]
    right_inv := fun x => by rw [S.act_mul,mul_inv_cancel,S.act_one]
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  map_one' := RingEquiv.ext (S.act_one e)
  map_mul' w v := RingEquiv.ext (fun z => (S.act_mul e w v z).symm)

variable [IsDomain (P.imageRing e)]
set_option synthInstance.maxHeartbeats 100000 in
theorem fixed_normalized (w : W) (z : Coord e) :
    Normalize.action (S.action e) w (P.pullback e z) = P.pullback e z := by
  change Normalize.action _ _ (algebraMap _ _ (P.projection e z)) = _
  rw [Normalize.action_base]
  exact congrArg (algebraMap _ _) (Subtype.ext (S.fixed e w z))

end Reparam
end
end Commuting.OrbitData
