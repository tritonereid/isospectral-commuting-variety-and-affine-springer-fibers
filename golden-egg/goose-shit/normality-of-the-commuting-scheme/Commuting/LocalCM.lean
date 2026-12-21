import Commuting.LocalDepth

/-! Comparison with the local equality depth = Krull dimension.
This uses genuine regular sequences in the maximal ideal of each
local ring and proves the upper bound on their lengths as well. -/
namespace Commuting
open Module IsLocalRing RingTheory.Sequence
noncomputable section
namespace Depth
variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

def lengths : Set ℕ :=
  {n | ∃ xs : List R, xs.length = n ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧
    RingTheory.Sequence.IsRegular M xs}

variable [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M]

omit [IsNoetherianRing R] in
theorem length_iff (n : ℕ) : n ∈ lengths R M ↔ AtLeast (maximalIdeal R) M n := by
  constructor
  · rintro ⟨xs,rfl,hm,hr⟩
    exact ⟨xs,rfl,hm,hr.toIsWeaklyRegular⟩
  · rintro ⟨xs,rfl,hm,hr⟩
    exact ⟨xs,rfl,hm,(isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hm).mpr hr⟩

theorem length_le {n : ℕ} (h : n ∈ lengths R M) :
    n ≤ (maximalIdeal R).height.toNat := by
  obtain ⟨p,hp⟩ := associatedPrimes.nonempty R M
  have b := height_bound _ ((length_iff R M n).mp h) hp
    (le_maximalIdeal (IsAssociatedPrime.isPrime hp).ne_top)
  exact le_trans (Nat.le_add_left n _) b

theorem greatest_iff :
    IsGreatest (lengths R M) (maximalIdeal R).height.toNat ↔
      AtLeast (maximalIdeal R) M (maximalIdeal R).height.toNat :=
  ⟨fun h => (length_iff R M _).mp h.1,
    fun h => ⟨(length_iff R M _).mpr h,fun _ h' => length_le R M h'⟩⟩

end Depth

/-- Measured independently in each localized ring. -/
def LocalCM (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∀ p : Ideal R, ∀ [_hp : p.IsPrime],
    ∃ n : ℕ, IsGreatest (Depth.lengths (Localization.AtPrime p) (Localization.AtPrime p)) n ∧
      (↑(n : ENat) : WithBot ENat) = ringKrullDim (Localization.AtPrime p)

variable {R : Type*} [CommRing R]

theorem local_height (p : Ideal R) [p.IsPrime] :
    (maximalIdeal (Localization.AtPrime p)).height = p.height := by
  apply WithBot.coe_injective
  rw [maximalIdeal_height_eq_ringKrullDim,IsLocalization.AtPrime.ringKrullDim_eq_height p]

theorem CohenMacaulay.to_local (cm : CohenMacaulay R) : LocalCM R := by
  letI := cm.1
  refine ⟨inferInstance,fun p hp => ⟨p.height.toNat,?_,?_⟩⟩
  · have h := (Depth.local_iff.mp (Depth.all_primes cm.2)) p
    have h' := (Depth.ring_iff p _).mp h
    rw [← local_height p] at h' ⊢
    exact (Depth.greatest_iff _ _).mpr h'
  · rw [ENat.coe_toNat (Ideal.height_ne_top hp.ne_top),
      IsLocalization.AtPrime.ringKrullDim_eq_height p]

theorem LocalCM.to_cm (h : LocalCM R) : CohenMacaulay R := by
  letI := h.1
  apply Depth.cohenMacaulay_iff.mpr
  apply Depth.local_iff.mpr
  intro p hp
  obtain ⟨n,hn,he⟩ := h.2 p
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at he
  have eq : (n : ENat) = p.height := WithBot.coe_injective he
  rw [Depth.ring_iff,← eq,ENat.toNat_coe]
  exact (Depth.length_iff _ _ _).mp hn.1

theorem cohenMacaulay_iff_local : CohenMacaulay R ↔ LocalCM R :=
  ⟨CohenMacaulay.to_local,LocalCM.to_cm⟩

end
end Commuting
