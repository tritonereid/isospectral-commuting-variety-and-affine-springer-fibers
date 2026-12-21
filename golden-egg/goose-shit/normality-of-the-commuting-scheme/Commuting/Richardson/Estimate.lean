import Commuting.Richardson.Relations

/-! At any generic point of an irreducible component, the dimension of
the span of evaluated polynomial syzygies plus the rank of the Jacobian
of the reduced component is at most the original number of equations.
The original ideal need not be radical. -/
namespace Commuting.Richardson
open MvPolynomial Module
noncomputable section
variable {k K σ ι : Type*} [Field k] [Field K] [Algebra k K] (a : σ → K)
    [Fintype ι] (g : ι → MvPolynomial σ k)

def Generic :=
  RingHom.ker (aeval a : MvPolynomial σ k →ₐ[k] K) ∈
    (Ideal.span (Set.range g)).minimalPrimes

variable {a g} (h : Generic a g)

include h in
omit [Fintype ι] in
theorem zero (i : ι) : aeval a (g i) = 0 :=
  h.1.2 (Ideal.subset_span (Set.mem_range_self i))

include h in
omit [Fintype ι] in
theorem prime_test {q : Ideal (MvPolynomial σ K)} (hq : q.IsPrime) (hle : q ≤ m a)
    (hg : ∀ i, up K (g i) ∈ q) : ∀ p : MvPolynomial σ k, aeval a p = 0 → up K p ∈ q := by
  have he : q.comap (up K (k := k)) ≤ RingHom.ker (aeval a : MvPolynomial σ k →ₐ[k] K) := by
    intro p hp
    rw [RingHom.mem_ker,← evaluate_up]
    exact (eval_zero a _).mp (hle hp)
  have hj : Ideal.span (Set.range g) ≤ q.comap (up K (k := k)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hg i
  exact fun p hp => h.2 ⟨hq.comap _,hj⟩ he hp

include h in
theorem estimate [Fintype σ] :
    finrank K (Gradients a k) + finrank K (Relations a g) ≤ Fintype.card ι := by
  have hm : (m a).IsPrime := inferInstance
  have hm' : ∀ i, (up K ∘ g) i ∈ m a := by
    intro i
    rw [Function.comp_apply,eval_zero,evaluate_up,zero h]
  obtain ⟨r,hr,x,hx,dx⟩ := cut (up K ∘ g) (m a) hm.ne_top (Relations a g) hm'
  obtain ⟨s,hs,y,hy,dy⟩ := cut (diffVar a) (m a) hm.ne_top (Gradients a k) (coord_mem a)
  have hrs : Fintype.card σ ≤ Fintype.card (Fin r ⊕ Fin s) := by
    apply equations a (Sum.elim x y)
    constructor
    · refine ⟨hm,Ideal.span_le.mpr ?_⟩
      rintro _ ⟨i,rfl⟩
      cases i with
      | inl i => exact hx i
      | inr i => exact hy i
    intro q hq hle
    have he (i) := hq.2 (Ideal.subset_span (Set.mem_range_self i))
    have hg := dx q hq.1 hle (fun i => he (.inl i)) (fun _ hv =>
      Submodule.mem_sup_right (at_relation a g hv))
    have hv := dy q hq.1 hle (fun i => he (.inr i)) (fun _ hv =>
      at_gradient a q (prime_test h hq.1 hle hg) hv)
    rw [← span_diff,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hv i
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hrs
  omega
end
end Commuting.Richardson
