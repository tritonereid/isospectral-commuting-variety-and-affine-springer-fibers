import Commuting.Depth

namespace Commuting.Depth
variable {R : Type*} [CommRing R] (I : Ideal R)
  {M : Type*} [AddCommGroup M] [Module R M]

def Bad (S : Set (Ideal R)) : Prop :=
  S.Finite ∧ ∀ p ∈ S, p.IsPrime ∧ ¬ I ≤ p

theorem union {S T : Set (Ideal R)} (h : Bad I S) (k : Bad I T) : Bad I (S ∪ T) :=
  ⟨h.1.union k.1, fun p hp => hp.elim (h.2 p) (k.2 p)⟩

theorem avoid {S : Set (Ideal R)} (h : Bad I S) : ∃ r ∈ I, ∀ p ∈ S, r ∉ p := by
  by_contra! hn
  have sub : (I : Set R) ⊆ ⋃ p ∈ S, (p : Set R) := by
    intro x hx
    obtain ⟨p,hp,e⟩ := hn x hx
    exact Set.mem_biUnion hp e
  obtain ⟨p,hp,le⟩ := (Ideal.subset_union_prime_finite h.1 ⊥ ⊥
    (f := id) (fun p hp _ _ => (h.2 p hp).1)).mp sub
  exact (h.2 p hp).2 le

variable [IsNoetherianRing R]
theorem regular_of_avoid {r : R} (h : ∀ p ∈ associatedPrimes R M, r ∉ p) :
    IsSMulRegular M r := by
  by_contra he
  have : r ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact he
  obtain ⟨p,hp,e⟩ := Set.mem_iUnion₂.mp this
  exact h p hp e

variable [Module.Finite R M]
theorem bad_associated (h : ∀ p ∈ associatedPrimes R M, ¬ I ≤ p) :
    Bad I (associatedPrimes R M) :=
  ⟨associatedPrimes.finite R M, fun p hp => ⟨IsAssociatedPrime.isPrime hp,h p hp⟩⟩

/-- Choose a regular element compatible with all prefixes of a witness. -/
theorem generic_drop {n : ℕ} (h : AtLeast I M (n+1)) :
    ∃ S, Bad I S ∧ ∀ r : R, (∀ p ∈ S, r ∉ p) →
      IsSMulRegular M r ∧ AtLeast I (QuotSMulTop r M) n := by
  induction n generalizing M with
  | zero =>
    obtain ⟨a,ha,ra,_⟩ := (succ _ _ _).mp h
    exact ⟨associatedPrimes R M, bad_associated I (fun _ => avoids_of_regular I ha ra),
      fun _ hr => ⟨regular_of_avoid hr,zero _ _⟩⟩
  | succ n ih =>
    obtain ⟨a,ha,ra,h⟩ := (succ _ _ _).mp h
    obtain ⟨S,hS,gen⟩ := ih h
    have bad := bad_associated I (M := M) (fun _ => avoids_of_regular I ha ra)
    refine ⟨_,union I bad hS,fun r hr => ?_⟩
    have reg : IsSMulRegular M r := regular_of_avoid (fun p hp => hr p (Or.inl hp))
    obtain ⟨reg',depth⟩ := gen r (fun p hp => hr p (Or.inr hp))
    exact ⟨reg,(succ _ _ _).mpr ⟨a,ha,swap M ra reg reg',exchange I M depth⟩⟩

/-- Cutting by an arbitrary nonzerodivisor drops the depth by at most one. -/
theorem drop {n : ℕ} (h : AtLeast I M (n+1)) {y : R} (hy : IsSMulRegular M y) :
    AtLeast I (QuotSMulTop y M) n := by
  induction n generalizing M with
  | zero => exact zero _ _
  | succ n ih =>
    obtain ⟨S,hS,gen⟩ := generic_drop I h
    have bad := bad_associated I (M := QuotSMulTop y M) (fun _ => avoids_after_one I h hy)
    obtain ⟨r,hr,avoidance⟩ := avoid I (union I bad hS)
    have reg : IsSMulRegular (QuotSMulTop y M) r :=
      regular_of_avoid (fun p hp => avoidance p (Or.inl hp))
    obtain ⟨reg',depth⟩ := gen r (fun p hp => avoidance p (Or.inr hp))
    exact (succ _ _ _).mpr ⟨r,hr,reg,exchange I M (ih depth (swap M hy reg' reg))⟩

end Commuting.Depth
