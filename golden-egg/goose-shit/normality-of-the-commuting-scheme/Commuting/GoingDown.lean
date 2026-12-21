import Commuting.Normalization
import Commuting.Pushforward
import Mathlib.RingTheory.Invariant.Basic

namespace Commuting.Ginzburg
noncomputable section
variable {A B W : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem noetherian_of_split [IsNoetherianRing B] (p : B →ₗ[A] A)
    (hp : Function.LeftInverse p (algebraMap A B)) : IsNoetherianRing A := by
  have contract (I : Ideal A) : (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro x hx
    have hx' : algebraMap A B x ∈ I • (⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h : p (algebraMap A B x) ∈ I * ⊤ :=
      Submodule.smul_top_le_comap_smul_top I p hx'
    rwa [hp x,Ideal.mul_top] at h
  apply isNoetherian_iff.mpr
  have wf : WellFounded ((· > ·) : Ideal B → Ideal B → Prop) :=
    isNoetherian_iff.mp (inferInstance : IsNoetherianRing B)
  apply (InvImage.wf (fun I : Ideal A => I.map (algebraMap A B)) wf).mono
  intro I J h
  exact lt_of_le_of_ne (Ideal.map_mono h.le) (fun e => h.ne
    (by dsimp at e; rw [← contract I,← contract J,e]))

variable [Group W] [Fintype W] (σ : W →* (B ≃ₐ[A] B))

theorem integral_fixed : Algebra.IsIntegral (invariants σ) B := by
  letI : MulSemiringAction W B := {
    smul := fun w b => σ w b
    one_smul := fun b => by change σ 1 b = b; rw [map_one]; rfl
    mul_smul := fun w v b => by change σ (w*v) b = _; rw [map_mul]; rfl
    smul_zero := fun w => map_zero (σ w)
    smul_add := fun w => map_add (σ w)
    smul_one := fun w => map_one (σ w)
    smul_mul := fun w => map_mul (σ w) }
  letI : Algebra.IsInvariant (invariants σ) B W := ⟨fun b h => ⟨⟨b,h⟩,rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral _ _ W

def norm (x : B) : invariants σ :=
  ⟨∏ w, σ w x, fun g => by
    rw [map_prod]
    simpa only [map_mul,AlgEquiv.mul_apply] using
      (Group.mulLeft_bijective g).prod_comp (fun w => σ w x)⟩

/-- Move a prime above p by the group until it lies below Q. -/
theorem goingDown_fixed : Algebra.HasGoingDown (invariants σ) B := by
  letI := integral_fixed σ
  constructor
  intro p hp Q hQ lt
  have ker : Ideal.comap (algebraMap (invariants σ) B) ⊥ ≤ p := by
    intro x hx
    have e : x = 0 := Subtype.ext (show (x : B) = 0 from hx)
    rw [e]; exact zero_mem _
  obtain ⟨P,_,hP,hp'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p ⊥ ker
  let bad (w : W) : Ideal B := Q.comap (σ w)
  have sub : (P : Set B) ⊆ ⋃ w ∈ (Finset.univ : Finset W), (bad w : Set B) := by
    intro x hx
    have hn : norm σ x ∈ p := by
      rw [← hp']
      change (∏ w, σ w x) ∈ P
      exact hP.prod_mem_iff.mpr ⟨1,Finset.mem_univ _,by rw [map_one]; exact hx⟩
    have hn' : (∏ w, σ w x) ∈ Q := lt.le hn
    obtain ⟨w,hw,hx'⟩ := hQ.prod_mem_iff.mp hn'
    exact Set.mem_biUnion hw hx'
  obtain ⟨w,_,le⟩ := (Ideal.subset_union_prime (f := bad) 1 1
    (fun _ _ _ _ => Ideal.comap_isPrime _ _)).mp sub
  refine ⟨P.map (σ w),Ideal.map_le_iff_le_comap.mpr le,Ideal.map_isPrime_of_equiv _,⟨?_⟩⟩
  rw [← hp']
  ext x
  change (x : B) ∈ P ↔ (x : B) ∈ P.map (σ w)
  conv_rhs => rhs; rw [← x.property w]
  exact (Ideal.apply_mem_of_equiv_iff (f := (σ w).toRingEquiv)).symm

/-- Descent for an arbitrary tame finite group of automorphisms. -/
theorem fixed_cm (hu : IsUnit (Fintype.card W : invariants σ))
    (cm : CohenMacaulay B) : CohenMacaulay (invariants σ) := by
  obtain ⟨p,hp⟩ := fixed_retract σ hu
  letI := cm.1
  letI := noetherian_of_split p hp
  letI := integral_fixed σ
  letI := goingDown_fixed σ
  exact cm_of_retraction p hp (Depth.pushforward cm)

variable [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B]
  {F E : Type*} [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
  [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  [FiniteDimensional F E] [IsGalois F E]
  (j : B →ₐ[A] E) (hj : Function.Injective j)
  (covers : ∀ g : E ≃ₐ[F] E, ∃ w, ∀ b, g (j b) = j (σ w b))

include covers hj in
/-- Gi 1.3.5 from the CM assertion of Gi 1.3.4 and the generically
Galois finite morphism. No depth assumption on a pushforward. -/
theorem corollary135 (hu : IsUnit (Fintype.card W : invariants σ))
    (cmX : CohenMacaulay B) : CohenMacaulay (integralClosure A F) :=
  CohenMacaulay.of_equiv (normalizationFixed σ j hj covers).toRingEquiv (fixed_cm σ hu cmX)
end
end Commuting.Ginzburg
