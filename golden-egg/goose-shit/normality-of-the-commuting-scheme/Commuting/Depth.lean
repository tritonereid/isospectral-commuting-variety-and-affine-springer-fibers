import Commuting.CohenMacaulay
import Mathlib.RingTheory.Regular.Depth
open RingTheory.Sequence Submodule
open scoped Pointwise
namespace Commuting.Depth
variable {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M]

def AtLeast (n : ℕ) : Prop :=
  ∃ xs : List R, xs.length = n ∧ (∀ x ∈ xs, x ∈ I) ∧ IsWeaklyRegular M xs

theorem zero : AtLeast I M 0 := ⟨[],rfl,by simp,IsWeaklyRegular.nil R M⟩

theorem succ (n : ℕ) : AtLeast I M (n+1) ↔
    ∃ x ∈ I, IsSMulRegular M x ∧ AtLeast I (QuotSMulTop x M) n := by
  constructor
  · rintro ⟨_|⟨x,l⟩,hl,hm,hr⟩
    · simp at hl
    rw [isWeaklyRegular_cons_iff] at hr
    exact ⟨x,hm x List.mem_cons_self,hr.1,l,Nat.succ.inj hl,
      fun z hz => hm z (List.mem_cons_of_mem x hz),hr.2⟩
  · rintro ⟨x,hx,hreg,l,hl,hm,hr⟩
    refine ⟨x::l,by simp [hl],?_,(isWeaklyRegular_cons_iff _ _ _).mpr ⟨hreg,hr⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact hm _ hz

theorem truncate {n m : ℕ} (h : AtLeast I M n) (hm : m ≤ n) : AtLeast I M m := by
  obtain ⟨l,hl,hmem,hreg⟩ := h
  refine ⟨l.take m,by simp [hl,hm], fun z hz => hmem z (List.mem_of_mem_take hz),?_⟩
  apply ((isWeaklyRegular_append_iff M (l.take m) (l.drop m)).mp _).1
  rwa [List.take_append_drop]

theorem swap {a b : R} (ha : IsSMulRegular M a) (hb : IsSMulRegular M b)
    (h : IsSMulRegular (QuotSMulTop a M) b) : IsSMulRegular (QuotSMulTop b M) a := by
  rw [ha.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul,inf_comm,smul_comm,
    ← hb.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul]
  exact h

theorem exchange {a b : R} {n : ℕ} (h : AtLeast I (QuotSMulTop a (QuotSMulTop b M)) n) :
    AtLeast I (QuotSMulTop b (QuotSMulTop a M)) n := by
  obtain ⟨l,hl,hm,hr⟩ := h
  refine ⟨l,hl,hm,?_⟩
  have eq : Ideal.ofList [a,b] = Ideal.ofList [b,a] := by simp [sup_comm]
  have aux (x y : R) : IsWeaklyRegular (QuotSMulTop y (QuotSMulTop x M)) l ↔
      IsWeaklyRegular (M ⧸ (Ideal.ofList [x,y] • ⊤ : Submodule R M)) l := by
    rw [(quotOfListConsSMulTopEquivQuotSMulTopInner M x [y]).isWeaklyRegular_congr,
        Ideal.ofList_singleton, ideal_span_singleton_smul]
  rwa [aux,eq,← aux]

variable {M}
theorem avoids_of_regular {r : R} (hr : r ∈ I) (reg : IsSMulRegular M r)
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) : ¬ I ≤ p := by
  intro le
  obtain ⟨prime,x,hx⟩ := AssociatePrimes.mem_iff.mp hp
  have hx0 : x = 0 := by
    apply reg
    change r • x = r • (0 : M)
    rw [smul_zero]
    exact show r ∈ LinearMap.ker (LinearMap.toSpanSingleton R M x) from hx ▸ le hr
  apply prime.ne_top
  simp [hx,hx0]

/-- Two regular elements prevent a socle supported on I after quotient
by any regular element. This is the depth-two case of the depth lemma. -/
theorem avoids_after_one {n : ℕ} (h : AtLeast I M (n+2))
    {z : R} (hz : IsSMulRegular M z) {p : Ideal R}
    (hp : p ∈ associatedPrimes R (QuotSMulTop z M)) : ¬ I ≤ p := by
  obtain ⟨a,ha,ra,h⟩ := (succ _ _ _).mp h
  obtain ⟨b,hb,rb,_⟩ := (succ _ _ _).mp h
  intro le
  obtain ⟨prime,x,hx⟩ := AssociatePrimes.mem_iff.mp hp
  have hkill (r : R) (hr : r ∈ I) : r • x = 0 :=
    show r ∈ LinearMap.ker (LinearMap.toSpanSingleton R _ x) from hx ▸ le hr
  have hx0 : x = 0 := by
    obtain ⟨v,rfl⟩ := (z • (⊤ : Submodule R M)).mkQ_surjective x
    have aux (r : R) (hr : r ∈ I) : ∃ u : M, z • u = r • v := by
      specialize hkill r hr
      rw [← map_smul,mkQ_apply,Quotient.mk_eq_zero,mem_smul_pointwise_iff_exists] at hkill
      obtain ⟨u,_,hu⟩ := hkill
      exact ⟨u,hu⟩
    obtain ⟨u,hu⟩ := aux a ha
    obtain ⟨w,hw⟩ := aux b hb
    have e : a • w = b • u := by
      apply hz
      change z • (a • w) = z • (b • u)
      rw [smul_comm z a,smul_comm z b,hw,hu,smul_comm]
    have hu' : u ∈ a • (⊤ : Submodule R M) :=
      mem_of_isSMulRegular_quotient_of_smul_mem rb
        ((mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w,mem_top,e⟩)
    obtain ⟨t,_,ht⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hu'
    rw [mkQ_apply,Quotient.mk_eq_zero,mem_smul_pointwise_iff_exists]
    refine ⟨t,mem_top,ra ?_⟩
    change a • (z • t) = a • v
    rw [smul_comm,ht,hu]
  apply prime.ne_top
  simp [hx,hx0]

end Commuting.Depth
