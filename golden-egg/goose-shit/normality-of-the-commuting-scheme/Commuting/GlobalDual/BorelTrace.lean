import Commuting.GlobalDual.Borel
import Commuting.GlobalDual.DualOps
import Commuting.GlobalDual.Transfer
import Commuting.Pointwise.Input

/-! A trace from the degree-zero dual of the complex of Borel
forms. One needs only to identify this dual module compatibly with
multiplication by the two sets of Cartan coordinates. -/
namespace Commuting.Inner.BorelForms
open CategoryTheory Module LieAlgebra Flag GlobalDual Ginzburg.Parameter
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {Y : Koszul.Complex (Ambient ι k)} (b : BorelForms e C Y)
    {T : Type u} [CommRing T] [Algebra (Ambient ι k) T]
    [Algebra ((data H).imageRing e) T]

attribute [local instance] Paper.viaPullback Paper.ambientImage domain
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000

variable [IsScalarTower (Ambient ι k) ((data H).imageRing e) T]
    (J : T ≃ₗ[Ambient ι k] Dzero Y (Fintype.card ι))
    (K : T ≃ₐ[(data H).imageRing e] Xnorm e H)

def trace : Xnorm e H →ₗ[Coord e] Coord e :=
  transfer e (data H) (fun _ => rfl) K ((asRestriction b.rho).dualTrace.comp J.toLinearMap)

theorem detected (hp : GlobalDual.Perfect Y) (hd : Positive (dual Y (Fintype.card ι)))
    (hl : ∀ ℓ, Acts J (b.left ℓ) (algebraMap _ T ((data H).leftForm e ℓ)))
    (hr : ∀ ℓ, Acts J (b.right ℓ) (algebraMap _ T ((data H).rightForm e ℓ))) :
    Detected e H (b.trace J K) := by
  let M : DualMarkings (e := e) (data H) J := ⟨b.left,b.right,hl,hr⟩
  intro g x z h
  obtain ⟨s⟩ := directions e ((data H).ad g) x z h
  obtain ⟨q,hq,hr'⟩ := b.evaluate g x z h
  let p : (data H).Param := (g,x,z)
  exact transfer_detects e (data H) (fun _ => rfl) K
    ((asRestriction b.rho).dualTrace.comp J.toLinearMap) p
    (M.detects p (q.pull C.ofT) s hp hd (fun ℓ => q.eigen_pull (hq ℓ) C.ofT)
      (fun ℓ => q.eigen_pull (hr' ℓ) C.ofT))

end
end Commuting.Inner.BorelForms
