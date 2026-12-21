import Commuting.Richardson.Tangent

/-! Relations whose coefficients are constant in vertical directions.
Their span over the function field is stable under vertical derivations. -/
namespace Commuting.Richardson
open Module MvPolynomial
noncomputable section
universe u
variable {k K ι : Type u} [Field k] [Field K] [Algebra k K]
    (x : ι → K) (R : Submodule K (ι → K))

def constantPart (k : Type u) [Field k] [Algebra k K] : Submodule K (ι → K) :=
  Submodule.span K {v | v ∈ R ∧ ∀ d : Derivation k K K, values x k d = 0 → values v k d = 0}

theorem constant_le (k : Type u) [Field k] [Algebra k K] : constantPart x R k ≤ R :=
  Submodule.span_le.mpr fun _ h => h.1

theorem horizontal {v : ι → K} (hv : v ∈ R)
    (h : ∀ d : Derivation k K K, values x k d = 0 → values v k d = 0) :
    v ∈ constantPart x R k :=
  Submodule.subset_span ⟨hv,h⟩

theorem stable (d : Derivation k K K) (hd : values x k d = 0)
    {v : ι → K} (hv : v ∈ constantPart x R k) : values v k d ∈ constantPart x R k := by
  induction hv using Submodule.span_induction with
  | mem v h => rw [h.2 d hd]; exact Submodule.zero_mem _
  | zero =>
    rw [show values (0 : ι → K) k d = 0 from funext fun _ => map_zero d]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [show values (v+w) k d = values v k d + values w k d from funext fun i => map_add d (v i) (w i)]
    exact Submodule.add_mem _ hv hw
  | smul a v hv ih =>
    have e : values (a • v) k d = a • values v k d + (d a) • v := by
      funext i
      change d (a * v i) = a * d (v i) + d a * v i
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (v i)]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hv)

variable [Fintype ι]

theorem generic_coordinates [CharZero k] (p : MvPolynomial ι k)
    (h : Function.Surjective (values x k)) (hp : aeval x p = 0) : p = 0 := by
  classical
  induction p using WellFounded.induction (measure (fun q : MvPolynomial ι k => q.totalDegree)).wf with
  | h p ih =>
    have he : ∀ i, pderiv i p = 0 := by
      intro i
      by_contra hn
      apply hn
      apply ih _ (Density.lowers p i hn)
      obtain ⟨d,hd⟩ := h (Pi.single i 1)
      have hz := chain x d p
      rw [hp,map_zero,hd] at hz
      change 0 = grad x p ⬝ᵥ Pi.single i 1 at hz
      rw [dotProduct_single,mul_one] at hz
      exact hz.symm
    rw [Density.constant he,aeval_C] at hp
    have hz := (map_eq_zero_iff _ (algebraMap k K).injective).mp hp
    rw [Density.constant he,hz,map_zero]
end
end Commuting.Richardson
