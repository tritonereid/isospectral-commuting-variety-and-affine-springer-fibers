import Commuting.Roots.Projection
import Commuting.FlagDifferential

/-! The actual dual exact sequence and the restriction of the two
bracket Koszul complexes in the fibre of the chamber. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module Exterior CategoryTheory
open scoped TensorProduct
noncomputable section
universe u
variable {k L : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    [FiniteDimensional k L] [IsTriangularizable k H L]
    {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)

def fibre : Splitting k (Dual k H) (Dual k C.pos) (Dual k C.b) :=
  ⟨(dualProdDualEquivDual k H C.pos).trans (C.split B).symm.dualMap⟩

theorem fibre_a (t : Dual k H) (x : C.b) : (C.fibre B).a t x = t (C.project B x) := by
  change t ((C.split B).symm x).1 + (0 : Dual k C.pos) ((C.split B).symm x).2 = _
  rw [LinearMap.zero_apply,add_zero]
  rfl

theorem fibre_p (f : Dual k C.b) (z : C.pos) : (C.fibre B).p f z = f (C.ofN z) := by
  change f (C.split B (0,z)) = _
  rw [split_apply,map_zero,zero_add]

theorem fibre_exact :
    LinearMap.range (C.project B).dualMap = LinearMap.ker C.ofN.dualMap ∧
      Function.Surjective C.ofN.dualMap := by
  have ha : (C.fibre B).a = (C.project B).dualMap :=
    LinearMap.ext fun t => LinearMap.ext (C.fibre_a B t)
  have hp : (C.fibre B).p = C.ofN.dualMap :=
    LinearMap.ext fun f => LinearMap.ext (C.fibre_p B f)
  rw [← ha,← hp]
  exact ⟨(C.fibre B).exact,(C.fibre B).section_p.surjective⟩

variable (D : Diagonal H) (x y : C.b)

def bracketN : C.pos := ⟨⁅(x : L),(y : L)⁆,C.commutator D x.property y.property⟩

def bSection : Dual k (Dual k C.b) := Dual.eval k C.b ⁅x,y⁆
def nSection : Dual k (Dual k C.pos) := Dual.eval k C.pos (C.bracketN D x y)
def gSection : Dual k (Dual k L) := Dual.eval k L ⁅(x:L),(y:L)⁆

include D in
theorem cycles (t : Dual k H) :
    C.bSection x y ((C.fibre B).a t) = 0 := by
  change (C.fibre B).a t ⁅x,y⁆ = 0
  rw [fibre_a,C.project_bracket B D,map_zero]

theorem restriction (f : Dual k C.b) :
    C.nSection D x y ((C.fibre B).p f) = C.bSection x y f :=
  C.fibre_p B f _

def rho :
    complex (C.gSection x y) ⟶ complex (C.bSection x y) :=
  chainMap _ C.b.incl.toLinearMap.dualMap _ (fun _ => rfl)

def restrictN :
    complex (C.bSection x y) ⟶ complex (C.nSection D x y) :=
  chainMap _ (C.fibre B).p _ (C.restriction B D x y)

theorem lift_eval :
    (C.bSection x y).comp (C.fibre B).s = C.nSection D x y := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,← C.restriction B D,(C.fibre B).section_p f]

theorem fibre_layer (j : ℕ) (z : (⋀[k]^j (Dual k H)) ⊗[k] ExteriorAlgebra k (Dual k C.pos)) :
    layerD (C.fibre B).a (C.bSection x y) (C.cycles B D x y) j ((C.fibre B).layerIso j z) =
    (C.fibre B).layerIso j ((-1 : k)^j • TensorProduct.map LinearMap.id
      (Exterior.contraction (C.nSection D x y)) z) := by
  rw [(C.fibre B).layer_differential (C.bSection x y) (C.cycles B D x y),C.lift_eval B D]

end
end Commuting.Flag.Chamber
