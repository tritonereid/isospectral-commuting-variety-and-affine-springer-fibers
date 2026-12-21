import Commuting.GlobalDual.Specialize
import Commuting.GlobalDual.MarkedFlag

/-! A common marked coefficient ring for all layers. Only a chain
restriction and evaluations at actual flag points are used, without
any separate multiplication or adjointness data on the Borel side. -/
namespace Commuting.Inner
open CategoryTheory Module LieAlgebra Flag GlobalDual FibreModel
noncomputable section
universe u
variable {k L ι R : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (C : Chamber H) [CommRing R] (θ : Ambient ι k →+* R)
    (π : R →+* (data H).imageRing e) (B : Koszul.Complex R)

attribute [local instance] Paper.ambientImage
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2000000

structure MarkedSections where
  rho : Kg e ⟶ via θ B
  evaluate : ∀ (g : adjoint k L) (a b : H), Flag.Regular H a ∨ Flag.Regular H b →
    Nonempty (MarkedEvaluation rho (((data H).atParam e (g,a,b)).comp π)
      (inclusion ((data H).ad g) C.b) (finrank k H))

namespace MarkedSections
variable {e C θ π B} (F : MarkedSections e C θ π B)
    (hp : ∀ a, algebraMap (Ambient ι k) ((data H).imageRing e) a = π (θ a))
    (hs : Function.Surjective π)

def forms : BorelForms e C (via θ B) where
  rho := F.rho
  left ℓ := weight θ B (hs ((data H).leftForm e ℓ)).choose
  right ℓ := weight θ B (hs ((data H).rightForm e ℓ)).choose
  evaluate g x y h := by
    let p : (data H).Param := (g,x,y)
    let z := marked_point (data H) π hp p
    obtain ⟨q⟩ := F.evaluate g x y h
    refine ⟨q.forget z,fun ℓ => ?_,fun ℓ => ?_⟩
    · have hh := q.scalar z (hs ((data H).leftForm e ℓ)).choose
      rw [RingHom.comp_apply,(hs _).choose_spec] at hh
      exact hh
    · have hh := q.scalar z (hs ((data H).rightForm e ℓ)).choose
      rw [RingHom.comp_apply,(hs _).choose_spec] at hh
      exact hh

variable {N : Koszul.Complex R} {d : Ambient ι k}
    (D : DescentData π (N.homology 0) (θ d)) (p : Product R (N.homology 0))
    (S : Tower N (finrank k H)) (G : MarkedSections e C θ π (S.J 0))

def flag :
    letI := D.ring p
    letI := D.algebra p
    letI := D.ambient p θ
    MarkedFlag e C (S.via θ).filtration (D.identification θ p) := by
  letI := D.ring p
  letI := D.algebra p
  letI := D.ambient p θ
  refine ⟨rfl,(S.via θ).layers,G.forms hp D.onto,
    fun ℓ => weight θ N (D.onto ((data H).leftForm e ℓ)).choose,
    fun ℓ => weight θ N (D.onto ((data H).rightForm e ℓ)).choose,
    fun _ => S.preserves θ _,fun _ => S.preserves θ _,fun ℓ => ?_,fun ℓ => ?_⟩
  · have hv := weight_multiplies θ D p (D.onto ((data H).leftForm e ℓ)).choose
    rw [(D.onto _).choose_spec] at hv
    exact hv
  · have hv := weight_multiplies θ D p (D.onto ((data H).rightForm e ℓ)).choose
    rw [(D.onto _).choose_spec] at hv
    exact hv

variable {X : Koszul.Complex (Ambient ι k)} 
    (x : X ⟶ via θ N) (P : X ⟶ dual X (Fintype.card ι - LieAlgebra.rank k L))

theorem compatible
    (h : ∀ z : R, ∀ u : X ⟶ X,
      Homotopy (u ≫ x) (x ≫ weight θ N z) → GlobalDual.Adjoint P u) :
    letI := D.ring p
    letI := D.algebra p
    letI := D.ambient p θ
    (G.flag hp D p S).Compatible x P :=
  ⟨fun _ => h _,fun _ => h _⟩

end MarkedSections
end
end Commuting.Inner
