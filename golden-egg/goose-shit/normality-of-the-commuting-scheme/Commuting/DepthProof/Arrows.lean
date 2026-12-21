import Commuting.DepthProof.SemiPower
import Commuting.DepthProof.Res

/-! Čech arrows induced by semilinear maps over changes of chart. -/
namespace Commuting.Excess
open Module TensorProduct
noncomputable section
universe u
variable {R : Type u} [CommRing R] {U W : Base R}
    {G : Generators U} {J : Generators W} (f : Res G J)

namespace Res

def raw (p : ℕ) : V U.A U.I G.M p →ₛₗ[f.base] V W.A W.I J.M p :=
  TensorProduct.map f.coeff (semiPower f.gen p)

theorem raw_pure (p : ℕ) (g : Pol U.A U.I) (w : ⋀[U.A]^p G.M) :
    f.raw p (g ⊗ₜ[U.A] w) = f.pol g ⊗ₜ[W.A] semiPower f.gen p w := by
  rw [raw,TensorProduct.map_tmul]
  rfl

theorem raw_multi (p : ℕ) (g : Pol U.A U.I) (v : Fin p → G.M) :
    f.raw p (g ⊗ₜ[U.A] exteriorPower.ιMulti U.A p v) =
      f.pol g ⊗ₜ[W.A] exteriorPower.ιMulti W.A p (f.gen ∘ v) := by
  rw [raw_pure,semi_multi]

end Res

variable {F F' : Sites R} {S : Stage F} {T : Stage F'} (a : Arrows S T)

def Arrows.raw (p : ℕ) : S.Raw p →+ T.Raw p where
  toFun x b := ∑ j, a.sign b j • (a.hom b j).raw p (x (a.src b j))
  map_zero' := by funext b; simp
  map_add' := by intro x y; funext b; simp [smul_add,Finset.sum_add_distrib]

end
end Commuting.Excess
