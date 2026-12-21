import Commuting.AllPrimes
import Mathlib.RingTheory.Regular.Flat

/-! Local comparison for the regular-sequence definition of depth.
The local sequences need not come from a chosen global sequence. -/
namespace Commuting.Depth
open Module RingTheory.Sequence IsLocalRing
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem congr (J : Ideal R) (n : ℕ) (f : M ≃ₗ[R] N) :
    AtLeast J M n ↔ AtLeast J N n := by
  unfold AtLeast
  simp only [f.isWeaklyRegular_congr]

variable (p : Ideal R) [hp : p.IsPrime]

abbrev LocalM (p : Ideal R) [p.IsPrime] (M : Type*) [AddCommGroup M] [Module R M] :=
  LocalizedModule p.primeCompl M

def LocalAt (p : Ideal R) [p.IsPrime] (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :=
  AtLeast (maximalIdeal (Localization.AtPrime p)) (LocalM p M) n

def baseChange (M : Type*) [AddCommGroup M] [Module R M] :=
  (IsLocalizedModule.isBaseChange p.primeCompl (Localization.AtPrime p)
    (LocalizedModule.mkLinearMap p.primeCompl M)).equiv

theorem ring_iff (n : ℕ) : LocalAt p R n ↔
    AtLeast (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) n := by
  let e := (IsBaseChange.linearMap R (Localization.AtPrime p)).equiv
  exact congr _ _ ((baseChange p R).symm.trans e)

def localCut (M : Type*) [AddCommGroup M] [Module R M] (r : R) :
    LocalM p (QuotSMulTop r M) ≃ₗ[Localization.AtPrime p]
      QuotSMulTop (algebraMap R (Localization.AtPrime p) r) (LocalM p M) :=
  (baseChange p (QuotSMulTop r M)).symm.trans
    ((QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop r M (Localization.AtPrime p)).symm.trans
      (QuotSMulTop.congr _ (baseChange p M)))

theorem to_local {n : ℕ} (h : AtLeast p M n) : LocalAt p M n := by
  obtain ⟨xs,hl,hm,hr⟩ := h
  let L := Localization.AtPrime p
  refine ⟨xs.map (algebraMap R L),by rw [List.length_map,hl],?_,
    hr.of_isLocalizedModule L p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L p a).mpr (hm a ha)

variable [IsNoetherianRing R] [Module.Finite R M]

theorem local_drop {n : ℕ} (h : LocalAt p M (n+1)) {a : R} (ha : IsSMulRegular M a) :
    LocalAt p (QuotSMulTop a M) n := by
  let L := Localization.AtPrime p
  letI : Module.Flat R L := IsLocalization.flat L p.primeCompl
  have r : IsSMulRegular (LocalM p M) (algebraMap R L a) :=
    ha.of_flat_of_isBaseChange (IsLocalizedModule.isBaseChange p.primeCompl L
      (LocalizedModule.mkLinearMap p.primeCompl M))
  exact (congr _ _ (localCut p M a)).mpr (drop _ h r)

omit [IsNoetherianRing R] [Module.Finite R M] in
theorem local_avoids {n : ℕ} (h : LocalAt p M (n+1)) : p ∉ associatedPrimes R M := by
  intro ass
  have hm := associatedPrimes.mem_associatePrimes_localizedModule_atPrime_of_mem_associated_primes ass
  obtain ⟨r,hr,reg,_⟩ := (succ _ _ _).mp h
  exact avoids_of_regular _ hr reg hm le_rfl

/-- Uniformly high local depth on V(J) gives a single global regular
sequence in J. -/
theorem local_to_global (J : Ideal R) (n : ℕ)
    (h : ∀ q : Ideal R, ∀ [_hq : q.IsPrime], J ≤ q → LocalAt q M n) :
    AtLeast J M n := by
  induction n generalizing M with
  | zero => exact zero J M
  | succ n ih =>
    have bad : Bad J (associatedPrimes R M) := by
      apply bad_associated
      intro q ass le
      haveI := IsAssociatedPrime.isPrime ass
      exact local_avoids q (h q le) ass
    obtain ⟨a,ha,havoid⟩ := avoid J bad
    have reg : IsSMulRegular M a := regular_of_avoid havoid
    exact (succ _ _ _).mpr ⟨a,ha,reg,ih (fun q _ le => local_drop q (h q le) reg)⟩

theorem local_iff : MaximalCM R M ↔
    ∀ q : Ideal R, ∀ [_hq : q.IsPrime], LocalAt q M q.height.toNat := by
  constructor
  · intro h q hq
    exact to_local q (h q hq _ (ENat.coe_toNat (Ideal.height_ne_top hq.ne_top)).le)
  · intro h q hq n hn
    apply local_to_global
    intro r hr le
    apply truncate _ _ (h r)
    have bound := hn.trans (Ideal.height_mono le)
    simpa using ENat.toNat_le_toNat bound (Ideal.height_ne_top hr.ne_top)

end
end Commuting.Depth
