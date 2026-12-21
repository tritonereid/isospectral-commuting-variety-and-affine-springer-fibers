import Commuting.DepthProof.Arrows
import Commuting.DepthProof.Transport

/-! Compatibility of the homogeneous Koszul terms with a commuting
square of semilinear maps. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra
noncomputable section
universe u
variable {A B M N P Q : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
    {f : A →+* B} (g : M →ₛₗ[f] N) (g' : P →ₛₗ[f] Q)
    (s : M →ₗ[A] P) (t : N →ₗ[B] Q)

theorem semi_induced (e : ∀ x, g' (s x) = t (g x)) (p : ℕ) (x : ⋀[A]^p M) :
    semiPower g' p (induced s p x) = induced t p (semiPower g p x) := by
  suffices h : ∀ y : ExteriorAlgebra A M, semiExterior g' (ExteriorAlgebra.map s y) =
      ExteriorAlgebra.map t (semiExterior g y) from Subtype.ext (h x.val)
  intro y
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes,semi_algebra,semi_algebra,AlgHom.commutes]
  | ι x => rw [map_apply_ι,semi_ι,semi_ι,map_apply_ι,e]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy,map_mul,map_mul]

theorem semi_wedge (p : ℕ) (v : M) (x : ⋀[A]^p M) :
    semiPower g (p+1) (wedge v p x) = wedge (g v) p (semiPower g p x) := by
  apply Subtype.ext
  change semiExterior g (ι A v * x.val) = _
  rw [map_mul,semi_ι]
  rfl

theorem wedge_neg (p : ℕ) (v : M) (x : ⋀[A]^p M) :
    wedge (-v) p x = -wedge v p x := by
  apply Subtype.ext
  change ι A (-v) * x.val = _
  rw [map_neg,neg_mul]
  rfl

namespace Res
variable {R : Type u} [CommRing R] {U W : Base R}
    {G G' : Generators U} {J J' : Generators W} (a : Res G J) (b : Res G' J')

theorem natural (ef : a.base = b.base) (ep : a.pol = b.pol)
    (u : G.M →ₗ[U.A] G'.M) (v : J.M →ₗ[W.A] J'.M)
    (h : ∀ x, b.gen (u x) = v (a.gen x)) (p : ℕ) (x : V U.A U.I G.M p) :
    b.raw p (extend (induced u p) x) = extend (induced v p) (a.raw p x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul g w =>
    rw [extend_pure,raw_pure,raw_pure,extend_pure,ep]
    obtain ⟨f,l,r,d,k⟩ := a
    obtain ⟨f',l',r',d',k'⟩ := b
    change f = f' at ef
    subst f'
    exact congrArg (fun y => l' g ⊗ₜ[W.A] y) (semi_induced k k' u v h p w)

theorem shift (v : G.M) (w : J.M) (e : a.gen v = -w) (p : ℕ) (x : V U.A U.I G.M p) :
    a.raw (p+1) (extend (wedge v p) x) = - extend (wedge w p) (a.raw p x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | tmul g x =>
    rw [extend_pure,raw_pure,raw_pure,extend_pure,semi_wedge,e,wedge_neg,tmul_neg]

end Res
end
end Commuting.Excess
