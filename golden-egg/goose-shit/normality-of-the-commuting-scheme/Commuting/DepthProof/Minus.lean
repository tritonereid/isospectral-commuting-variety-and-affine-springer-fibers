import Commuting.DepthProof.Compare

/-! Contraction by a signed linear form commutes with restriction
up to the corresponding sign. -/
namespace Commuting.Excess
open Module Exterior ExteriorAlgebra
noncomputable section
universe u
variable {A B M N : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {f : A →+* B} (g : M →ₛₗ[f] N)

theorem semi_smul (a : A) (x : ExteriorAlgebra A M) :
    semiExterior g (a • x) = f a • semiExterior g x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,semi_algebra]

variable {d : Dual A M} {e : Dual B N} (h : ∀ x, e (g x) = -f (d x))

include h in
theorem signed_contraction {p : ℕ} {x : ExteriorAlgebra A M} (hx : x ∈ ⋀[A]^p M) :
    contraction e (semiExterior g x) = -semiExterior g (contraction d x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [semi_algebra,contraction,contraction,CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap,map_zero,neg_zero]
  | add x y _ _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | mem_mul m hm n y hy ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul,semi_ι,generator,generator,h,ih,map_sub,semi_smul,map_mul,semi_ι,
      neg_smul,mul_neg,neg_sub_neg,neg_sub]

namespace Line
variable {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
    (D : Splitting A A P M) (E : Splitting B B Q N)

theorem plain_head (p : ℕ) (x : ⋀[A]^(p+1) M) :
    plain D p (head D p x) = differential D.head p x := by
  have h' := D.expand x.val
  obtain ⟨a,b,h'⟩ := h'
  apply Subtype.ext
  change D.lift (D.takeHead x.val) = contraction D.head x.val
  rw [h',D.takeHead_sum,map_add,D.contraction_lift,zero_add,Splitting.u,generator,
    D.head_a,one_smul,D.contraction_lift,mul_zero,sub_zero]

theorem head_natural (l : P →ₛₗ[f] Q) (hp : ∀ x, g (D.s x) = E.s (l x))
    (hd : ∀ x, E.head (g x) = -f (D.head x))
    (p : ℕ) (x : ⋀[A]^(p+1) M) :
    head E p (semiPower g (p+1) x) = -semiPower l p (head D p x) := by
  apply Function.LeftInverse.injective (tail_plain E p)
  rw [plain_head,map_neg]
  change _ = -induced E.s p (semiPower l p (head D p x))
  rw [← semi_induced l g D.s E.s hp]
  change _ = -semiPower g p (plain D p (head D p x))
  rw [plain_head]
  exact Subtype.ext (signed_contraction g hd x.property)

end Line
end
end Commuting.Excess
