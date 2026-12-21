import Commuting.GlobalDual.Detector

/-!
Pair against a negative degree element and pass to degree zero
modulo an ideal. This gives the degree-zero part of the transpose
when the negative element is the image of the Koszul volume.
-/
namespace Commuting.GlobalDual
open CategoryTheory Module Ginzburg.Parameter
noncomputable section
universe u
variable {A B k : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing k]
    {Y : Koszul.Complex A} {d : ℕ} (P : Y ⟶ dual Y d) (v : low Y d)
    (h : Closed (algebraMap A B) Y d v)

def evaluate : Z Y 0 →ₗ[A] B :=
  (Algebra.linearMap A B).comp
    (((Module.Dual.eval A _ v).comp (bilinear P)).comp (Z Y 0).subtype)

include h in
theorem kills_boundaries :
    LinearMap.range (boundary Y) ≤ LinearMap.ker (evaluate (B := B) P v) := by
  rintro z ⟨c,rfl⟩
  change algebraMap A B (bilinear P (down Y 0 c) v) = 0
  rw [bilinear_boundary]
  exact h _

include h in
def transpose : Y.homology 0 →ₗ[A] B :=
  ((LinearMap.range (boundary Y)).liftQ (evaluate P v)
    (kills_boundaries P v h)).comp (identify Y).hom.hom

theorem transpose_class (z : Z Y 0) :
    transpose P v h (classMap Y z) = algebraMap A B (bilinear P z.val v) := by
  have hz : (identify Y).hom.hom (classMap Y z) = (LinearMap.range (boundary Y)).mkQ z :=
    (identify Y).toLinearEquiv.apply_symm_apply _
  rw [transpose,LinearMap.comp_apply,hz]
  rfl

theorem transpose_detects [QuasiIso P] (hp : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i))
    (π : B →+* k) {φ : A →+* k} (he : ∀ r, π (algebraMap A B r) = φ r)
    (hs : Function.Surjective φ) (μ : Detector φ Y d) :
    ∃ z : Z Y 0, π (transpose P v h (classMap Y z)) = μ.eval v := by
  obtain ⟨z,hz⟩ := μ.represents hs hp P van
  refine ⟨z,?_⟩
  rw [transpose_class,he,hz]
  intro f
  rw [← he,h f,map_zero]

end
end Commuting.GlobalDual
