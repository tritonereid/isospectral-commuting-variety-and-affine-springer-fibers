import Commuting.AlgebraV2.Product
import Commuting.Cup.Cohomology
import Commuting.GlobalDual.Sections

/-! Equation (2) over the ring of marked coordinates. The map is
the actual degree-zero map induced by the bottom quotient of the
Cartan filtration. The algebra structures come from Čech products. -/
namespace Commuting
open CategoryTheory HomologicalComplex GlobalDual FibreModel Vanishing
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {N B : Koszul.Complex R}

theorem Cup.UnitPair.homology_unit (m : Cup.UnitPair B) (n : Cup.UnitPair N)
    (f : B ⟶ N) (h : f.f 0 m.unit = n.unit) :
    homologyMap f 0 m.product.unit = n.product.unit :=
  homologyMap_class f ⟨m.unit,m.closed⟩ ⟨n.unit,n.closed⟩ h

namespace GlobalDual.Tower
variable {r : ℕ} (F : Tower N r)
    (hv : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (N.homology i))

def reduction : F.J 0 ⟶ N := F.proj 0 ≫ F.bottom.hom

include hv in
theorem iso_reduction : IsIso (homologyMap F.reduction 0) := by
  letI : IsIso (homologyMap (F.proj 0) 0) := F.filtration.iso_proj hv
  rw [reduction,homologyMap_comp]
  infer_instance

def zeroEquiv : (F.J 0).homology 0 ≃ₗ[R] N.homology 0 :=
  letI := F.iso_reduction hv
  (asIso (homologyMap F.reduction 0)).toLinearEquiv

theorem zeroEquiv_apply (x : (F.J 0).homology 0) :
    F.zeroEquiv hv x = homologyMap F.reduction 0 x := rfl

variable {φ : R →+* S} {d : R} (D : DescentData φ (N.homology 0) d)
    (m : Cup.UnitPair (F.J 0)) (n : Cup.UnitPair N)
    (h : F.reduction.f 0 m.unit = n.unit)

abbrev borelData := D.source (F.zeroEquiv hv)

def zeroAlgebra :
    letI := (F.borelData hv D).ring m.product
    letI := (F.borelData hv D).algebra m.product
    letI := D.ring n.product
    letI := D.algebra n.product
    (F.J 0).homology 0 ≃ₐ[S] N.homology 0 :=
  D.algEquiv (F.zeroEquiv hv) m.product n.product (m.homology_unit n F.reduction h)

theorem zeroAlgebra_apply (x : (F.J 0).homology 0) :
    letI := (F.borelData hv D).ring m.product
    letI := (F.borelData hv D).algebra m.product
    letI := D.ring n.product
    letI := D.algebra n.product
    F.zeroAlgebra hv D m n h x = homologyMap F.reduction 0 x := rfl

end GlobalDual.Tower
end
end Commuting
