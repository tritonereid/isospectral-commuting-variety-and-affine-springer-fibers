import Commuting.V2.Origin
import Commuting.V2.Weights
import Commuting.Theorem

/-! Page 3. Extract the diagonal of τ, divide by its value at the origin,
and compare the resulting splitting with the invariant-ring isomorphism. -/
namespace Commuting.V2
open DirectSum Paper
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Module.Basis ι k L) (P : OrbitData k L G) [IsDomain (P.imageRing e)]
    (t : P.normalized e →ₗ[Coord e] Coord e)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

def normalizedTrace : P.normalized e →ₗ[Coord e] Coord e :=
  algebraMap k (Coord e) (point e 0 0 (lie_zero _) (t 1))⁻¹ •
    tauZero (biPiece e) (pieces e P) t (graded e P)

theorem normalizedTrace_apply {i : ℕ × ℕ} {x : P.normalized e}
    (hx : hasWeight e (P.normalizedScale e) i x) :
    normalizedTrace e P t x =
      (point e 0 0 (lie_zero _) (t 1))⁻¹ • proj (biPiece e) i (t x) := by
  rw [normalizedTrace,LinearMap.smul_apply,smul_eq_mul,Algebra.smul_def,
    tauZero_apply _ _ _ _ ((mem_pieces e P i x).mpr hx)]

theorem retraction (h : point e 0 0 (lie_zero _) (t 1) ≠ 0) :
    ∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i x → p x ∈ biPiece e i := by
  refine ⟨normalizedTrace e P t,fun a => ?_,fun i x hx => ?_⟩
  · change normalizedTrace e P t (algebraMap (Coord e) (P.normalized e) a) = a
    rw [normalizedTrace,LinearMap.smul_apply,smul_eq_mul,tauZero_unit,proj_origin,
      ← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul]
  · rw [normalizedTrace_apply e P t hx,Algebra.smul_def]
    simpa only [zero_add] using SetLike.GradedMul.mul_mem
      (scalar_degree_zero e (point e 0 0 (lie_zero _) (t 1))⁻¹)
      (decompose (biPiece e) (t x) i).property

theorem ambient_retraction (h : point e 0 0 (lie_zero _) (t 1) ≠ 0) :
    ∃ p : P.normalized e →ₗ[Ambient ι k] Coord e, Function.LeftInverse p (P.pullback e) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i x → p x ∈ biPiece e i := by
  obtain ⟨p,hp,hg⟩ := retraction e P t h
  exact ⟨p.restrictScalars (Ambient ι k),hp,hg⟩

variable {W : Type*} [Group W] [Fintype W] (S : OrbitData.Reparam P W)

def fixedIso (restriction : P.Chevalley e S)
    (p : P.normalized e →ₗ[Coord e] Coord e) (hp : Function.LeftInverse p (P.pullback e)) :
    GradedFixedIso (biPiece e) (pieces e P) (weyl e P S) := by
  refine ⟨fixedEquiv (weyl e P S) p hp ?_,fun _ => rfl,
    reflect_degree (biPiece e) (pieces e P) (P.pullback e) hp.injective (graded e P)⟩
  intro b
  obtain ⟨a,c,ha,he⟩ := (P.pencil e S restriction).denominators
    (P.image_injective e hp.injective) b.val b.property
  exact ⟨a,c,ha,Subtype.ext he⟩

/-- Under single-element restriction, the bigraded splitting and the
canonical bigraded invariant-ring isomorphism are equivalent. -/
theorem retraction_iff (restriction : P.Chevalley e S) :
    (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i x → p x ∈ biPiece e i) ↔
    Nonempty (GradedFixedIso (biPiece e) (pieces e P) (weyl e P S)) := by
  refine ⟨fun ⟨p,hp,_⟩ => ⟨fixedIso e P S restriction p hp⟩,?_⟩
  rintro ⟨f⟩
  have hu : IsUnit (Fintype.card W : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨p,hp⟩ := Ginzburg.reynolds (weyl e P S) f.equiv
    (by simpa using hu.map (algebraMap k (Coord e)))
  apply retraction e P p
  rw [show p 1 = 1 by simpa using hp 1,map_one]
  exact one_ne_zero

end
end Commuting.V2
