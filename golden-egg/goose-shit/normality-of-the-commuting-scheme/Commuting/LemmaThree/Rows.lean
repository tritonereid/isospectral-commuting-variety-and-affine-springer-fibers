import Commuting.LemmaThree.Units
import Commuting.Irreducible

/-! Units on the inverse images of the two Cartan charts.
Only the polynomiality along each line and the absence of nonconstant
units on the group are used. -/
namespace Commuting.OrbitData
noncomputable section
open Module
variable {k L ι G : Type*} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) (P : OrbitData k L G)

theorem constant_row (x : P.imageRing e) (g : G) (a : P.t)
    (hx : ∀ b, x.val (g,a,b) ≠ 0) (b c : P.t) : x.val (g,a,b) = x.val (g,a,c) := by
  obtain ⟨p,hp⟩ := P.restrict_path e g a b a c x
  have hp' : ∀ t, p.eval t ≠ 0 := by
    intro t
    rw [hp]
    simpa only [path,sub_self,smul_zero,add_zero] using hx (b+t • (c-b))
  have h := constant_path p hp'
  simpa [hp,path,add_comm] using h.symm

theorem constant_col (x : P.imageRing e) (g : G) (b : P.t)
    (hx : ∀ a, x.val (g,a,b) ≠ 0) (a c : P.t) : x.val (g,a,b) = x.val (g,c,b) := by
  obtain ⟨p,hp⟩ := P.restrict_path e g a b c b x
  have hp' : ∀ t, p.eval t ≠ 0 := by
    intro t
    rw [hp]
    simpa only [path,sub_self,smul_zero,add_zero] using hx (a+t • (c-a))
  have h := constant_path p hp'
  simpa [hp,path,add_comm] using h.symm

variable [Group G] (U : P.RegularAction)
def RegularAction.ConstantUnits : Prop :=
  ∀ z : U.functions, (∀ g, z.val g ≠ 0) → ∀ g, z.val g = z.val 1

variable (δ : P.t → k) (a₀ : P.t) (h₀ : δ a₀ ≠ 0)
    (x y : P.imageRing e) (n m : ℕ)
    (hx : ∀ g a, δ a ≠ 0 → ∀ b, x.val (g,a,b) ≠ 0)
    (hy : ∀ g b, δ b ≠ 0 → ∀ a, y.val (g,a,b) ≠ 0)
    (hxy : ∀ g a b, x.val (g,a,b) * δ b ^ m = y.val (g,a,b) * δ a ^ n)

include h₀ hx hy hxy in
theorem row_scalar (hu : U.ConstantUnits) :
    ∃ c : kˣ, ∀ g a, δ a ≠ 0 → ∀ b, x.val (g,a,b) = c.val * δ a ^ n := by
  have hpow := pow_ne_zero m h₀
  let z : U.functions := ⟨_,P.in_functions e U a₀ a₀ y⟩
  have hz (g : G) : y.val (g,a₀,a₀) = y.val (1,a₀,a₀) := hu z (fun h => hy h a₀ h₀ a₀) g
  refine ⟨Units.mk0 (y.val (1,a₀,a₀) / δ a₀ ^ m) (div_ne_zero (hy 1 a₀ h₀ a₀) hpow),?_⟩
  intro g a ha b
  change _ = y.val (1,a₀,a₀) / δ a₀ ^ m * δ a ^ n
  rw [P.constant_row e x g a (hx g a ha) b a₀,div_mul_eq_mul_div,eq_div_iff hpow,
    hxy,P.constant_col e y g a₀ (hy g a₀ h₀) a a₀,hz]

end
end Commuting.OrbitData
