import Commuting.Syzygy.Local

/-! Hilbert's syzygy bound in the form used to terminate the
resolution of a complex. At each step a module acquires one more
regular element of every given regular sequence. -/
namespace Commuting.Syzygy
open RingTheory.Sequence Function Module
noncomputable section
variable {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}

def Through (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∀ l : List R, l.length ≤ n → IsWeaklyRegular R l → IsWeaklyRegular M l

theorem zero : Through R M 0 := by
  intro l hl _
  rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
  exact IsWeaklyRegular.nil _ _

theorem step {n : ℕ} (hq : Through R Q n) [Module.Projective R N]
    (hi : Injective f) (he : Exact f g) (hs : Surjective g) : Through R M (n+1) := by
  intro l hl hr
  have hn : IsWeaklyRegular N l :=
    ((TensorProduct.lid R N).isWeaklyRegular_congr _).mp hr.isWeaklyRegular_rTensor
  constructor
  intro j hj
  have hp : IsWeaklyRegular Q (l.take j) := by
    apply hq _ (by rw [List.length_take]; omega)
    exact ((isWeaklyRegular_append_iff R (l.take j) (l.drop j)).mp
      (by rwa [List.take_append_drop])).1
  exact (hn.regular_mod_prev j hj).of_injective _ (injective_mod hi he hs hp)

variable {k σ : Type*} [Field k] [IsAlgClosed k] [Fintype σ]
variable (M : Type*) [AddCommGroup M] [Module (MvPolynomial σ k) M]
    [Module.Finite (MvPolynomial σ k) M]

theorem terminate (h : Through (MvPolynomial σ k) M (Fintype.card σ)) :
    Module.Projective (MvPolynomial σ k) M := by
  classical
  apply projective
  intro p hp
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hp
  let l := (Finset.univ : Finset σ).toList
  refine ⟨l.map (diffVar x),?_,h _ (by simp [l]) (sequence_regular x l (Finset.nodup_toList _))⟩
  rw [hx,vanishing_span,partialIdeal]
  apply congrArg Ideal.span
  ext r
  simp [l]

end
end Commuting.Syzygy
