import Commuting.DepthDrop
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace Commuting.Depth
open RingTheory.Sequence
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem height_le [Algebra.HasGoingDown A B] {p : Ideal A} [p.IsPrime]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] : p.height ≤ P.height := by
  rw [Ideal.height_eq_primeHeight,Ideal.height_eq_primeHeight,
    Ideal.primeHeight,Ideal.primeHeight,Order.height_eq_iSup_last_eq]
  refine iSup₂_le fun l hl => ?_
  haveI : P.LiesOver l.last.asIdeal := by rw [hl]; infer_instance
  obtain ⟨L,hL,last,_⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  rw [← hL,← last]
  exact Order.length_le_height_last

variable [IsNoetherianRing B] (m : Ideal A) [hm : m.IsMaximal]

include hm in
/-- Construct simultaneous regular elements downstairs. The induction
runs on B-modules, avoiding contractions of their associated primes. -/
theorem descend_sequence {M : Type*} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (n : ℕ) (h : ∀ P : Ideal B, P.IsPrime → P.LiesOver m → AtLeast P M n) :
    ∃ l : List A, l.length = n ∧ (∀ x ∈ l, x ∈ m) ∧
      IsWeaklyRegular M (l.map (algebraMap A B)) := by
  induction n generalizing M with
  | zero => exact ⟨[],rfl,by simp,IsWeaklyRegular.nil _ _⟩
  | succ n ih =>
    have bad : Bad m (Ideal.under A '' associatedPrimes B M) := by
      refine ⟨(associatedPrimes.finite B M).image _,?_⟩
      rintro _ ⟨P,hP,rfl⟩
      haveI := IsAssociatedPrime.isPrime hP
      have hp : (P.under A).IsPrime := Ideal.comap_isPrime _ _
      refine ⟨hp,fun le => ?_⟩
      have over : P.LiesOver m := ⟨hm.eq_of_le hp.ne_top le⟩
      obtain ⟨x,hx,hreg,_⟩ := (succ _ _ _).mp (h P inferInstance over)
      exact avoids_of_regular P hx hreg hP le_rfl
    obtain ⟨a,ha,avoidance⟩ := avoid _ bad
    have ra : IsSMulRegular M (algebraMap A B a) :=
      regular_of_avoid fun p hp => avoidance _ ⟨p,hp,rfl⟩
    obtain ⟨l,hl,hm',reg⟩ := ih (M := QuotSMulTop (algebraMap A B a) M)
      (fun P hp over => drop P (h P hp over) ra)
    exact ⟨a::l,by simp [hl], by simpa using And.intro ha hm',
      (isWeaklyRegular_cons_iff _ _ _).mpr ⟨ra,reg⟩⟩

omit [IsNoetherianRing B] in
/-- The finite pushforward step of Gi §6.4 for integral going-down extensions. -/
theorem pushforward [IsNoetherianRing A] [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B]
    (cm : CohenMacaulay B) : FullDepth A B := by
  letI := cm.1
  intro p hp
  have e := ENat.coe_toNat (Ideal.height_ne_top hp.ne_top)
  have aux (P : Ideal B) (hP : P.IsPrime) (hov : P.LiesOver p) :
      AtLeast P B p.height.toNat := by
    have mx : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (hov.over ▸ hp)
    obtain ⟨l,hm,hl,hr⟩ := cm.2 P mx
    have le : (p.height.toNat : ENat) ≤ (l.length : ENat) := by
      rw [e,hl]
      exact height_le P
    exact truncate P B (n := l.length) ⟨l,rfl,hm,hr⟩ (by exact_mod_cast le)
  obtain ⟨l,hl,hm,hr⟩ := descend_sequence p _ aux
  exact ⟨l,hm,by rw [hl,e],(isWeaklyRegular_map_algebraMap_iff B B _).mp hr⟩

end Commuting.Depth
