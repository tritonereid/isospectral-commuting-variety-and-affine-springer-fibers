import Commuting.Smooth.Projector
import Mathlib.Algebra.Module.Projective

/-! The family of kernels is a vector bundle over the regular
semisimple locus. The splitting works over arbitrary base changes. -/
namespace Commuting.Regular
open LieAlgebra Module MvPolynomial Richardson Matrix
noncomputable section
variable {k L ι R S : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) [FiniteDimensional k L]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def atCoord (x : ι → R) (P : Matrix ι ι (Base ι k)) : Matrix ι ι R :=
  (aeval x : Base ι k →ₐ[k] R).toRingHom.mapMatrix P

omit [FiniteDimensional k L] in
theorem atCoord_univ (x : ι → R) : atCoord x (Flag.universal e) = mat e x := by
  apply Matrix.ext
  intro i j
  change aeval x (∑ r, X r * C (e.coord i ⁅e r,e j⁆)) = _
  simp [mat_apply]

theorem atCoord_natural (P : Matrix ι ι (Base ι k)) (f : R →ₐ[k] S) (x y : ι → R) :
    f ∘ (atCoord x P *ᵥ y) = atCoord (f ∘ x) P *ᵥ (f ∘ y) := by
  have he : f.comp (aeval x) = (aeval (f ∘ x) : Base ι k →ₐ[k] S) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]; rfl
  have h : (atCoord x P).map f.toRingHom = atCoord (f ∘ x) P :=
    Matrix.ext fun i j => DFunLike.congr_fun he (P i j)
  funext i
  exact (f.toRingHom.map_mulVec _ _ _).trans (by rw [h]; rfl)

variable [CharZero k] [IsAlgClosed k] [HasCentralRadical k L] (x : ι → R)

theorem image_commutes (y : ι → R) : br e x (atCoord x (Q e) *ᵥ y) = 0 := by
  have h := congrArg (aeval x : Base ι k →ₐ[k] R).toRingHom.mapMatrix (Q_killed e)
  rw [map_mul,map_zero] at h
  rw [br,← atCoord_univ e x,mulVec_mulVec,atCoord,atCoord,h,zero_mulVec]

omit [CharZero k] [HasCentralRadical k L] in
theorem central_value (y : ι → R) (hy : br e x y = 0) :
    atCoord x (Q e) *ᵥ y = aeval x (disc e) • y := by
  have he : atCoord x (Q e) = atCoord x (correction e) * mat e x +
      aeval x (disc e) • (1 : Matrix ι ι R) := by
    rw [← atCoord_univ e x,Q_eq]
    unfold atCoord
    rw [map_add,map_mul]
    congr 1
    apply Matrix.ext
    intro i j
    change aeval x ((disc e • (1 : Matrix ι ι (Base ι k))) i j) = _
    by_cases h : i = j <;> simp [h]
  change mat e x *ᵥ y = 0 at hy
  rw [he,add_mulVec,← mulVec_mulVec,hy,mulVec_zero,zero_add,smul_mulVec,one_mulVec]

def kernel : Submodule R (ι → R) := LinearMap.ker (mat e x).mulVecLin

def split (u : R) : (ι → R) →ₗ[R] kernel e x :=
  (u • (atCoord x (Q e)).mulVecLin).codRestrict _ fun y =>
    Submodule.smul_mem (kernel e x) u (image_commutes e x y)

theorem split_left (u : R) (hu : u * aeval x (disc e) = 1) (y : kernel e x) :
    split e x u y.val = y := by
  apply Subtype.ext
  change u • (atCoord x (Q e) *ᵥ y.val) = y.val
  rw [central_value e x _ y.property,smul_smul,hu,one_smul]

theorem projective (h : IsUnit (aeval x (disc e))) : Module.Projective R (kernel e x) := by
  obtain ⟨u,hu⟩ := h.exists_left_inv
  exact Module.Projective.of_split (kernel e x).subtype (split e x u)
    (LinearMap.ext (split_left e x u hu))
end
end Commuting.Regular
