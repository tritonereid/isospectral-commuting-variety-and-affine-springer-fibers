import Commuting.Richardson.Taylor

/-! Syzygies evaluated at a generic point and gradients of the prime ideal.
Both give linear relations modulo a product with the point ideal. -/
namespace Commuting.Richardson
open MvPolynomial Module
noncomputable section
variable {k K σ ι : Type*} [Field k] [Field K] [Algebra k K] (a : σ → K)
    [Fintype ι] (g : ι → MvPolynomial σ k)

def Relations : Submodule K (ι → K) :=
  Submodule.span K {v | ∃ s : ι → MvPolynomial σ k, (∑ i, s i * g i) = 0 ∧
    ∀ i, aeval a (s i) = v i}

theorem relation (s : ι → MvPolynomial σ k) (h : (∑ i, s i * g i) = 0) :
    (fun i => aeval a (s i)) ∈ Relations a g :=
  Submodule.subset_span ⟨s,h,fun _ => rfl⟩

def Gradients (k : Type*) [Field k] [Algebra k K] : Submodule K (σ → K) :=
  Submodule.span K {v | ∃ p : MvPolynomial σ k, aeval a p = 0 ∧ grad a p = v}

theorem at_relation {v : ι → K} (hv : v ∈ Relations a g) :
    combo (up K ∘ g) v ∈ m a * Ideal.span (Set.range (up K ∘ g)) := by
  refine span_mem _ ?_ hv
  rintro v ⟨s,hs,he⟩
  let J := Ideal.span (Set.range (up K ∘ g))
  have h : (∑ i, (up K (s i) - C (v i)) * up K (g i)) ∈ m a * J := by
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ (Ideal.subset_span (Set.mem_range_self i))
    rw [← he]
    exact residue a _
  simp only [sub_mul,Finset.sum_sub_distrib,← map_mul,← map_sum,hs,map_zero,zero_sub] at h
  apply (m a * J).neg_mem_iff.mp
  simp only [combo,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def,Function.comp_apply]
  exact h

theorem span_diff : Ideal.span (Set.range (diffVar a)) = m a := by
  rw [m,vanishing_span,partialIdeal,Set.image_univ]

variable [Fintype σ]

theorem at_gradient (q : Ideal (MvPolynomial σ K)) (h : ∀ p : MvPolynomial σ k,
    aeval a p = 0 → up K p ∈ q) {v : σ → K} (hv : v ∈ Gradients a k) :
    combo (diffVar a) v ∈ q ⊔ m a * Ideal.span (Set.range (diffVar a)) := by
  rw [span_diff]
  refine span_mem _ ?_ hv
  rintro _ ⟨p,hp,rfl⟩
  have he := taylor a p
  rw [hp,map_zero,sub_zero] at he
  exact sub_sub_cancel (up K p) (combo (diffVar a) (grad a p)) ▸
    Submodule.sub_mem (q ⊔ m a * m a) (Submodule.mem_sup_left (h p hp))
      (Submodule.mem_sup_right he)

end
end Commuting.Richardson
