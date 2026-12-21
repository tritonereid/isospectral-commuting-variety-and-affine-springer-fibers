import Commuting.Normal
import Mathlib.RingTheory.GradedAlgebra.Basic
open DirectSum
namespace Commuting
variable {A B I : Type*} [CommRing A] [CommRing B] [AddMonoid I] [DecidableEq I]
    (D : I → AddSubgroup A) (E : I → AddSubgroup B) [GradedRing D] [GradedRing E]

theorem component_natural (f : A →+* B) (h : ∀ i x, x ∈ D i → f x ∈ E i)
    (i : I) (a : A) :
    f (decompose D a i) = (decompose E (f a) i : B) := by
  induction a using DirectSum.Decomposition.inductionOn D with
  | zero => simp
  | add x y hx hy =>
    rw [decompose_add, map_add f x y, decompose_add]
    change f ((decompose D x i : A) + (decompose D y i : A)) =
      (decompose E (f x) i : B) + (decompose E (f y) i : B)
    rw [map_add,hx,hy]
  | @homogeneous j x =>
    by_cases hij : i = j
    · subst i
      rw [decompose_of_mem_same D x.property, decompose_of_mem_same E (h _ _ x.property)]
    · rw [decompose_of_mem_ne D x.property (Ne.symm hij), decompose_of_mem_ne E (h _ _ x.property) (Ne.symm hij),
        map_zero]

theorem reflect_degree (f : A →+* B) (inj : Function.Injective f)
    (h : ∀ i x, x ∈ D i → f x ∈ E i) (i : I) (x : A) :
    f x ∈ E i ↔ x ∈ D i := by
  refine ⟨fun hx => ?_,h i x⟩
  have e := component_natural D E f h i x
  rw [decompose_of_mem_same E hx] at e
  exact (inj e) ▸ (decompose D x i).property

/-- A bigraded algebra isomorphism to the fixed subring, with degrees
induced from the ambient bigraded algebra. -/
structure GradedFixedIso [Algebra A B] {W : Type*} (σ : W → B ≃ₐ[A] B) where
  equiv : A ≃ₐ[A] invariants σ
  forward : ∀ a : A, (equiv a : B) = algebraMap A B a
  degree : ∀ i a, (equiv a : B) ∈ E i ↔ a ∈ D i

end Commuting
