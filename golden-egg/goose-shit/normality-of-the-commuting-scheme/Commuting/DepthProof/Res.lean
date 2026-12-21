import Commuting.DepthProof.Stage
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Restrictions of coordinates and generators between two charts. -/
namespace Commuting.Excess
open Module MvPolynomial
noncomputable section
universe u
variable {R : Type u} [CommRing R] {U W : Base R}
    (G : Generators U) (J : Generators W)

structure Res where
  base : U.A →+* W.A
  pol : Pol U.A U.I →+* Pol W.A W.I
  constants : ∀ r, pol (C r) = C (base r)
  linear : ∀ i, (pol (X i)).IsHomogeneous 1
  gen : G.M →ₛₗ[base] J.M

namespace Res
variable {G J} (f : Res G J)

def coeff : Pol U.A U.I →ₛₗ[f.base] Pol W.A W.I where
  toFun := f.pol
  map_add' := map_add _
  map_smul' r p := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change f.pol (C r * p) = C (f.base r) * f.pol p
    rw [map_mul,f.constants]

end Res

variable {F F' : Sites R} (S : Stage F) (T : Stage F')

structure Arrows where
  count : F'.face → ℕ
  src : ∀ b, Fin (count b) → F.face
  sign : ∀ b, Fin (count b) → ℤ
  hom : ∀ b i, Res (S (src b i)) (T b)

end
end Commuting.Excess
