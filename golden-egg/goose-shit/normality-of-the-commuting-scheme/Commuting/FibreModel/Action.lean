import Commuting.FibreModel.DescentData
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The descended algebra structure on degree-zero cohomology.
R is the marked polynomial ring, S its quotient by the simultaneous
Cartan relations, and A is the original unmarked polynomial ring. -/
namespace Commuting.FibreModel.DescentData
open CategoryTheory
noncomputable section
universe u v w
variable {R : Type u} {S : Type w} {M : Type v} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] {φ : R →+* S} {d : R}
    (D : DescentData φ M d) (p : Product R M)

abbrev ring := p.ring D.generator
abbrev marked : letI := D.ring p; Algebra R M := p.algebra D.generator

theorem kernel :
    letI := D.ring p
    letI := D.marked p
    RingHom.ker φ ≤ RingHom.ker (algebraMap R M) := by
  letI := D.ring p
  letI := D.marked p
  intro r hr
  exact D.ann r hr p.unit

def descend : letI := D.ring p; S →+* M :=
  letI := D.ring p
  letI := D.marked p
  RingHom.liftOfRightInverse φ _ D.onto.hasRightInverse.choose_spec
    ⟨algebraMap R M,D.kernel p⟩

theorem descend_φ (r : R) :
    letI := D.ring p
    letI := D.marked p
    D.descend p (φ r) = algebraMap R M r := by
  letI := D.ring p
  letI := D.marked p
  exact DFunLike.congr_fun (RingHom.liftOfRightInverse_comp φ _ D.onto.hasRightInverse.choose_spec
    ⟨algebraMap R M,D.kernel p⟩) r

def algebra : letI := D.ring p; Algebra S M :=
  letI := D.ring p
  (D.descend p).toAlgebra

theorem compatible (r : R) (x : M) :
    letI := D.ring p
    letI := D.algebra p
    φ r • x = r • x := by
  letI := D.ring p
  letI := D.algebra p
  letI := D.marked p
  rw [Algebra.smul_def]
  change D.descend p (φ r) * x = _
  rw [D.descend_φ p r,← Algebra.smul_def]

variable {A : Type*} [CommRing A] (θ : A →+* R)

def ambient : letI := D.ring p; Algebra A M :=
  letI := D.ring p
  letI := D.marked p
  ((algebraMap R M).comp θ).toAlgebra

theorem tower [Algebra A S] (h : ∀ a, algebraMap A S a = φ (θ a)) :
    letI := D.ring p
    letI := D.algebra p
    letI := D.ambient p θ
    IsScalarTower A S M := by
  letI := D.ring p
  letI := D.algebra p
  letI := D.ambient p θ
  letI := D.marked p
  apply IsScalarTower.of_algebraMap_eq (R := A) (S := S) (A := M)
  intro a
  rw [h]
  exact (D.descend_φ p _).symm

def forgetIso :
    letI := D.ring p
    letI := D.ambient p θ
    (ModuleCat.restrictScalars θ).obj (ModuleCat.of R M) ≅ ModuleCat.of A M := by
  letI := D.ring p
  letI := D.ambient p θ
  letI := D.marked p
  let e : (ModuleCat.restrictScalars θ).obj (ModuleCat.of R M) ≃ₗ[A] M := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => by
      change θ a • (show M from x) = algebraMap R M (θ a) * (show M from x)
      exact Algebra.smul_def _ _ }
  exact e.toModuleIso

end
end Commuting.FibreModel.DescentData
