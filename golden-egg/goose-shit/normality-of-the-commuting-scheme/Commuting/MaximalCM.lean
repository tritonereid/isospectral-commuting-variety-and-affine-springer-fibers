import Commuting.Pushforward

namespace Commuting.Depth
open RingTheory.Sequence

/-- Full depth at all primes, stated with global regular sequences.
For the full-support finite modules in the application the sequences can
be chosen by avoiding finitely many associated primes. -/
def MaximalCM (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ p : Ideal R, p.IsPrime → ∀ n : ℕ, (n : ENat) ≤ p.height → AtLeast p M n

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]

theorem contraction [Algebra.IsIntegral R S] (q : Ideal S) [q.IsPrime] :
    q.height ≤ (q.comap (algebraMap R S)).height := by
  rw [Ideal.height_eq_primeHeight,Ideal.height_eq_primeHeight]
  let f := PrimeSpectrum.comap (algebraMap R S)
  have sm : StrictMono f := by
    intro x y h
    obtain ⟨hle,z,hz,hz'⟩ := SetLike.lt_iff_le_and_exists.mp (show x.asIdeal < y.asIdeal from h)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hz,hz'⟩
      (Algebra.IsIntegral.isIntegral (R := R) z)
  exact Order.height_le_height_apply_of_strictMono f sm ⟨q,inferInstance⟩

theorem finite_algebra [IsNoetherianRing R] [Module.Finite R S] (h : MaximalCM R S) :
    CohenMacaulay S := by
  letI := IsNoetherianRing.of_finite R S
  refine ⟨inferInstance,fun q hq => ?_⟩
  have he := ENat.coe_toNat (Ideal.height_ne_top hq.ne_top)
  obtain ⟨l,hl,hm,hr⟩ := h (q.comap (algebraMap R S)) (Ideal.comap_isPrime _ _)
    q.height.toNat (he.le.trans (contraction q))
  refine ⟨l.map (algebraMap R S),?_,by rw [List.length_map,hl,he],
    (isWeaklyRegular_map_algebraMap_iff S S l).mpr hr⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hm y hy

variable [IsNoetherianRing R] [Module.Finite R M]

/-- A closed set all of whose points have depth at least n admits
one sequence of length n in its ideal. -/
theorem supported (I : Ideal R) (n : ℕ)
    (h : ∀ p : Ideal R, p.IsPrime → I ≤ p → AtLeast p M n) : AtLeast I M n := by
  induction n generalizing M with
  | zero => exact zero I M
  | succ n ih =>
    have bad : Bad I (associatedPrimes R M) := by
      apply bad_associated
      intro p hp le
      obtain ⟨r,hr,hreg,_⟩ := (succ _ _ _).mp (h p (IsAssociatedPrime.isPrime hp) le)
      exact avoids_of_regular p hr hreg hp le_rfl
    obtain ⟨a,ha,avoidance⟩ := avoid I bad
    have reg : IsSMulRegular M a := regular_of_avoid avoidance
    exact (succ _ _ _).mpr ⟨a,ha,reg,ih (fun p hp le => drop p (h p hp le) reg)⟩

theorem depth_of_codimension (h : MaximalCM R M) (I : Ideal R) (n : ℕ)
    (hc : ∀ p : Ideal R, p.IsPrime → I ≤ p → (n : ENat) ≤ p.height) :
    AtLeast I M n :=
  supported I n (fun p hp le => h p hp n (hc p hp le))

theorem torsion_free [IsDomain R] (h : MaximalCM R M) {x : M} {a : R} (ha : a ≠ 0)
    (hx : a • x = 0) : x = 0 := by
  have d : AtLeast (Ideal.span {a}) M 1 := by
    apply depth_of_codimension h
    intro p hp le
    have hlt : (⊥ : Ideal R) < p :=
      bot_lt_iff_ne_bot.mpr (fun he => ha (show a ∈ (⊥ : Ideal R) from
        he ▸ le (Ideal.subset_span (Set.mem_singleton a))))
    haveI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
    have e := Ideal.primeHeight_add_one_le_of_lt hlt
    rwa [← Ideal.height_eq_primeHeight,← Ideal.height_eq_primeHeight,Ideal.height_bot,
      zero_add,← Nat.cast_one] at e
  obtain ⟨r,hr,reg,_⟩ := (succ _ _ 0).mp d
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
  apply reg
  change (a * s) • x = (a * s) • (0 : M)
  rw [mul_comm,mul_smul,hx,smul_zero,smul_zero]
end Commuting.Depth
