import Commuting.Richardson.Lie.Matrix

/-! Evaluate a chosen ordering of the two universal coordinates over any
coefficient algebra, including algebras with nilpotents. -/
namespace Commuting.Regular
open Module MvPolynomial Richardson
noncomputable section
variable {k L ι R S : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def coordinate (k : Type*) [Field k] (b : Bool) (i : ι) : Ambient ι k :=
  if b then X (.inr i) else X (.inl i)

def arg (b : Bool) (f : Ambient ι k →ₐ[k] R) := f ∘ coordinate k b

def pair (b : Bool) (x y : ι → R) : Ambient ι k →ₐ[k] R :=
  if b then aeval (Sum.elim y x) else aeval (Sum.elim x y)

omit [Fintype ι] in
theorem arg_left (b : Bool) (x y : ι → R) : arg b (pair (k := k) b x y) = x := by
  cases b <;> ext i <;> simp [arg,pair,coordinate]

omit [Fintype ι] in
theorem arg_right (b : Bool) (x y : ι → R) : arg (!b) (pair (k := k) b x y) = y := by
  cases b <;> ext i <;> simp [arg,pair,coordinate]

omit [Fintype ι] in
theorem arg_comp (b : Bool) (f : Ambient ι k →ₐ[k] R) (g : R →ₐ[k] S) :
    arg b (g.comp f) = g ∘ arg b f := rfl

omit [Fintype ι] in
theorem determined (b : Bool) {f g : Ambient ι k →ₐ[k] R}
    (hx : arg b f = arg b g) (hy : arg (!b) f = arg (!b) g) : f = g := by
  apply algHom_ext
  cases b
  · rintro (i|i)
    · exact congrFun hx i
    · exact congrFun hy i
  · rintro (i|i)
    · exact congrFun hy i
    · exact congrFun hx i

theorem br_skew (x y : ι → R) : br e y x = -br e x y := by
  funext i
  rw [← Richardson.eval_eq,Pi.neg_apply,← Richardson.eval_eq]
  simp only [equation,map_sum,map_mul,aeval_C,aeval_X,Sum.elim_inl,Sum.elim_inr,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  rw [← lie_skew,map_neg,Finsupp.neg_apply,map_neg,neg_mul,mul_comm (y r)]

theorem relation (b : Bool) (f : Ambient ι k →ₐ[k] R) :
    bracketIdeal e ≤ RingHom.ker f ↔ br e (arg b f) (arg (!b) f) = 0 := by
  have he : f = pair b (arg b f) (arg (!b) f) :=
    determined b (arg_left _ _ _).symm (arg_right _ _ _).symm
  have h (x y : ι → R) : bracketIdeal e ≤ RingHom.ker
      (aeval (Sum.elim x y) : Ambient ι k →ₐ[k] R) ↔ br e x y = 0 := by
    simp only [bracketIdeal,Ideal.span_le,Set.range_subset_iff,SetLike.mem_coe,
      RingHom.mem_ker,Richardson.eval_eq,_root_.funext_iff,Pi.zero_apply]
  conv_lhs => rw [he]
  cases b
  · exact h _ _
  · exact (h _ _).trans (by rw [br_skew,neg_eq_zero])

def baseMap (k ι : Type*) [Field k] (b : Bool) : MvPolynomial ι k →ₐ[k] Ambient ι k :=
  aeval (coordinate k b)

omit [Fintype ι] in
theorem base_comp (b : Bool) (f : Ambient ι k →ₐ[k] R) :
    f.comp (baseMap k ι b) = aeval (arg b f) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,baseMap,aeval_X,aeval_X]; rfl

omit [Fintype ι] in
theorem base_inj (b : Bool) : Function.Injective (baseMap k ι b) := by
  let f := pair (k := k) b (X : ι → MvPolynomial ι k) 0
  have h : f.comp (baseMap k ι b) = AlgHom.id k _ := by
    rw [base_comp,arg_left]
    exact algHom_ext fun i => aeval_X _ _
  exact Function.LeftInverse.injective (show Function.LeftInverse f (baseMap k ι b) from
    DFunLike.congr_fun h)

end
end Commuting.Regular
