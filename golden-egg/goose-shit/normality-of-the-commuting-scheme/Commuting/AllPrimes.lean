import Commuting.Associated
import Commuting.MaximalCM

/-! Equivalence of the regular-sequence tests at maximal ideals and at
all prime ideals, for finite modules over Noetherian rings. -/
namespace Commuting.Depth
open Submodule
variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem height_step {p q : Ideal R} [hp : p.IsPrime] [hq : q.IsPrime] (h : p < q) :
    p.height.toNat + 1 ≤ q.height.toNat := by
  have le : p.height + 1 ≤ q.height := by
    rw [Ideal.height_eq_primeHeight,Ideal.height_eq_primeHeight]
    exact Ideal.primeHeight_add_one_le_of_lt h
  have h' : (↑(p.height.toNat+1 : ℕ) : ENat) ≤ q.height.toNat := by
    rw [Nat.cast_add,Nat.cast_one,ENat.coe_toNat (Ideal.height_ne_top hp.ne_top),
      ENat.coe_toNat (Ideal.height_ne_top hq.ne_top)]
    exact le
  exact_mod_cast h'

/-- The length of a regular sequence inside q is bounded by the
distance to any associated prime below q. -/
theorem height_bound (q : Ideal R) [hq : q.IsPrime] {n : ℕ} (h : AtLeast q M n)
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) (le : p ≤ q) :
    p.height.toNat + n ≤ q.height.toNat := by
  induction n generalizing M p with
  | zero => exact ENat.toNat_le_toNat (Ideal.height_mono le) (Ideal.height_ne_top hq.ne_top)
  | succ n ih =>
    obtain ⟨r,hr,reg,h'⟩ := (succ _ _ _).mp h
    obtain ⟨p',hp',lt,le'⟩ := raise_associated q hp le hr reg
    haveI := IsAssociatedPrime.isPrime hp
    haveI := IsAssociatedPrime.isPrime hp'
    have := height_step lt
    have := ih h' hp' le'
    omega

/-- A simultaneous depth inequality over all closed specializations
of p. The witnesses are sequences in the original ring. -/
theorem generize (p : Ideal R) (m : ℕ)
    (h : ∀ q : Ideal R, q.IsMaximal → p ≤ q →
      ∃ n : ℕ, AtLeast q M n ∧ m + q.height.toNat ≤ n + p.height.toNat) :
    AtLeast p M m := by
  induction m generalizing M with
  | zero => exact zero _ _
  | succ m ih =>
    have bad : Bad p (associatedPrimes R M) := by
      apply bad_associated
      intro r hr inc
      haveI := IsAssociatedPrime.isPrime hr
      obtain ⟨q,hq,le⟩ := Ideal.exists_le_maximal r this.ne_top
      obtain ⟨n,hn,size⟩ := h q hq (inc.trans le)
      have bound := height_bound q hn hr le
      have heights := ENat.toNat_le_toNat (Ideal.height_mono inc)
        (Ideal.height_ne_top (IsAssociatedPrime.isPrime hr).ne_top)
      omega
    obtain ⟨a,ha,havoid⟩ := avoid p bad
    have reg : IsSMulRegular M a := regular_of_avoid havoid
    refine (succ _ _ _).mpr ⟨a,ha,reg,ih ?_⟩
    intro q hq le
    obtain ⟨n,hn,size⟩ := h q hq le
    have hle := ENat.toNat_le_toNat (Ideal.height_mono le) (Ideal.height_ne_top hq.ne_top)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨n,drop q hn reg,by omega⟩

theorem all_primes (h : FullDepth R M) : MaximalCM R M := by
  intro p hp m hm
  apply generize
  intro q hq _
  obtain ⟨xs,hxs,len,regular⟩ := h q hq
  refine ⟨xs.length,⟨xs,rfl,hxs,regular⟩,?_⟩
  have hle : m ≤ p.height.toNat := by
    simpa using ENat.toNat_le_toNat hm (Ideal.height_ne_top hp.ne_top)
  have hlen : q.height.toNat = xs.length := by simp [← len]
  omega

omit [Module.Finite R M] in
theorem closed_points (h : MaximalCM R M) : FullDepth R M := by
  intro m hm
  have he := ENat.coe_toNat (Ideal.height_ne_top hm.ne_top)
  obtain ⟨l,hl,mem,reg⟩ := h m hm.isPrime _ he.le
  exact ⟨l,mem,by rw [hl,he],reg⟩

theorem maximalCM_iff : MaximalCM R M ↔ FullDepth R M :=
  ⟨closed_points,all_primes⟩

theorem cohenMacaulay_iff : CohenMacaulay R ↔ MaximalCM R R :=
  ⟨fun h => all_primes h.2,fun h => ⟨inferInstance,closed_points h⟩⟩

end Commuting.Depth
