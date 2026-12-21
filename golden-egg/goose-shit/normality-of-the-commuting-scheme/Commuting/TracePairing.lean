import Commuting.Trace
import Mathlib.RingTheory.Trace.Basic

namespace Commuting.TracePairing
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A functional is perfect when multiplication followed by this
functional identifies the algebra with its linear dual. -/
def pair (t : S →ₗ[R] R) : S →ₗ[R] (S →ₗ[R] R) where
  toFun u := t.comp (LinearMap.mul R S u)
  map_add' a b := LinearMap.ext fun x => by simp
  map_smul' r a := LinearMap.ext fun x => by simp

theorem perfect_twist (tr t : S →ₗ[R] R) (ht : Function.Surjective (pair t))
    (htr : Function.Bijective (pair tr)) :
    ∃! u : S, IsUnit u ∧ ∀ x, t x = tr (u*x) := by
  obtain ⟨u,hu⟩ := htr.2 t
  obtain ⟨v,hv⟩ := ht tr
  have e : ∀ x, t x = tr (u*x) := fun x => (DFunLike.congr_fun hu x).symm
  have ev : ∀ x, tr x = t (v*x) := fun x => (DFunLike.congr_fun hv x).symm
  have huv : u*v = 1 := by
    apply htr.1
    ext x
    change tr (u*v*x) = tr (1*x)
    rw [mul_assoc,← e,← ev,one_mul]
  refine ⟨u,⟨isUnit_of_mul_eq_one _ _ huv,e⟩,fun z hz => htr.1 ?_⟩
  rw [hu]
  exact LinearMap.ext fun x => (hz.2 x).symm

/-- Equivariance over an automorphism of the base. -/
theorem invariant (tr t : S →ₗ[R] R) (htr : Function.Injective (pair tr))
    (u : S) (hu : ∀ x, t x = tr (u*x)) (g : S ≃+* S) (g₀ : R ≃+* R)
    (eg : ∀ x, t (g x) = g₀ (t x)) (eg' : ∀ x, tr (g x) = g₀ (tr x)) : g u = u := by
  apply htr
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  change tr (g u * g x) = tr (u * g x)
  rw [← map_mul,eg',← hu,← eg,hu]

section Split
variable {W : Type*} [Fintype W] [DecidableEq W]

def splitTrace : (W → R) →ₗ[R] R where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by simp [Finset.mul_sum]

theorem splitTrace_eq : (Algebra.trace R (W → R)) = splitTrace := by
  apply LinearMap.ext
  intro x
  rw [Algebra.trace_apply,LinearMap.trace_eq_matrix_trace R (Pi.basisFun R W),Matrix.trace]
  simp [ splitTrace,Matrix.diag]

theorem split_perfect : Function.Bijective (pair (splitTrace (R := R) (W := W))) := by
  constructor
  · intro u v h
    ext i
    have e : ∑ j, u j * (Pi.single i (1:R) : W → R) j = ∑ j, v j * (Pi.single i (1:R) : W → R) j :=
      DFunLike.congr_fun h (Pi.single i 1)
    simpa [Pi.single_apply] using e
  · intro t
    refine ⟨fun i => t (Pi.single i 1),LinearMap.ext fun x => ?_⟩
    have e : x = ∑ i, x i • (Pi.single i (1:R) : W → R) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    change ∑ i, t (Pi.single i 1) * x i = t x
    conv_rhs => rw [e,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end Split
end
end Commuting.TracePairing
