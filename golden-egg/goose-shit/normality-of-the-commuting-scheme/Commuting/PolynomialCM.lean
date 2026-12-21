import Commuting.CohenMacaulay
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz

namespace Commuting
open MvPolynomial RingTheory.Sequence
noncomputable section
variable {k σ : Type*} [Field k] (a : σ → k)

def diffVar (i : σ) : MvPolynomial σ k := X i - C (a i)

def partialIdeal (s : Set σ) := Ideal.span (diffVar a '' s)

open Classical in
def substitute (s : Set σ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval (fun i => if i ∈ s then C (a i) else X i)

theorem partial_mem (s : Set σ) (p : MvPolynomial σ k) :
    p ∈ partialIdeal a s ↔ substitute a s p = 0 := by
  classical
  constructor
  · suffices partialIdeal a s ≤ RingHom.ker (substitute a s) from fun h => this h
    rw [partialIdeal, Ideal.span_le]
    rintro _ ⟨i,hi,rfl⟩
    simp [RingHom.mem_ker,substitute,diffVar,hi]
  · let q := Ideal.Quotient.mkₐ k (partialIdeal a s)
    have eq : q = q.comp (substitute a s) := by
      ext i
      rw [AlgHom.comp_apply,substitute,aeval_X]
      split
      · rename_i hi
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_image_of_mem _ hi))
      · rfl
    intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [eq, AlgHom.comp_apply, hp, map_zero]

theorem diffVar_ne (i : σ) : diffVar a i ≠ 0 := by
  intro h
  have he := congrArg (aeval (fun _ : σ => a i + 1)) h
  simp [diffVar] at he

theorem partial_regular (s : Set σ) (i : σ) (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ k ⧸ partialIdeal a s) (diffVar a i) := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro p hp
  rw [smul_eq_mul, partial_mem, map_mul] at hp
  have he : substitute a s (diffVar a i) = diffVar a i := by simp [substitute,diffVar,hi]
  rw [partial_mem]
  exact (mul_eq_zero.mp hp).resolve_left (by rw [he]; exact diffVar_ne a i)

theorem sequence_regular (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ k) (l.map (diffVar a)) := by
  constructor
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have fresh : l[i] ∉ l.take i := by
    intro h
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take] at h
    have := hl.getElem_inj_iff.mp h
    rw [List.length_take] at hj
    omega
  rw [List.getElem_map, ← List.map_take]
  have e : Ideal.ofList ((l.take i).map (diffVar a)) =
      partialIdeal a {j | j ∈ l.take i} := by
    apply congrArg Ideal.span
    exact Set.ext fun _ => List.mem_map
  rw [e]
  rw [show ∀ I : Ideal (MvPolynomial σ k), I • (⊤ : Ideal (MvPolynomial σ k)) = I from Ideal.mul_top]
  exact partial_regular a _ _ fresh

theorem vanishing_span : vanishingIdeal k {a} = partialIdeal a Set.univ := by
  have e : substitute a Set.univ = (Algebra.ofId k (MvPolynomial σ k)).comp (aeval a) := by
    ext i
    simp [substitute]
  ext p
  rw [partial_mem, e, AlgHom.comp_apply, mem_vanishingIdeal_singleton_iff]
  change _ ↔ C (aeval a p) = 0
  exact (map_eq_zero_iff _ (C_injective σ k)).symm

theorem polynomialCM [Fintype σ] [IsAlgClosed k] : CohenMacaulay (MvPolynomial σ k) := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro m hm
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hm
  have h : m.height ≤ (Fintype.card σ : ENat) := by
    apply (m.height_le_spanFinrank hm.ne_top).trans
    rw [hx,vanishing_span,partialIdeal]
    apply (Submodule.spanFinrank_span_le_encard _).trans
    simpa using Set.encard_image_le (diffVar x) Set.univ
  have ht := ENat.coe_toNat (ne_of_lt (lt_of_le_of_lt h (ENat.coe_lt_top _)))
  have hb : m.height.toNat ≤ Fintype.card σ := by exact_mod_cast ht.le.trans h
  let l := (Finset.univ : Finset σ).toList.take m.height.toNat
  refine ⟨l.map (diffVar x), ?_, ?_, sequence_regular x l ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [hx, mem_vanishingIdeal_singleton_iff]
    simp [diffVar]
  · simp [l,min_eq_left hb,ht]
  · exact (List.take_sublist _ _).nodup (Finset.nodup_toList _)

theorem CohenMacaulay.of_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : CohenMacaulay S) : CohenMacaulay R := by
  letI := h.1
  refine ⟨isNoetherianRing_of_ringEquiv S e.symm, ?_⟩
  intro m hm
  obtain ⟨l,hl,hlen,hreg⟩ := h.2 (Ideal.map e m) (Ideal.map_isMaximal_of_equiv e)
  refine ⟨l.map e.symm, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    rw [← Ideal.apply_mem_of_equiv_iff (f := e), e.apply_symm_apply]
    exact hl i hi
  · rw [List.length_map,hlen,e.height_map]
  · exact (AddEquiv.isWeaklyRegular_congr (e := e.symm.toAddEquiv) (as := l) (bs := l.map e.symm)
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
        (fun r _ x => map_mul e.symm r x)))).mp hreg
end
end Commuting
