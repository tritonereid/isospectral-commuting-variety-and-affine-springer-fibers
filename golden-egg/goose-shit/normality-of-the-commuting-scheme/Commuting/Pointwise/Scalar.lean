import Commuting.Pointwise.Weight
import Commuting.LemmaThree.Formula
import Commuting.LemmaThree.Descent

/-! Testing a functional on the two regular semisimple charts
using marked evaluations on the original parametrizing space. -/
namespace Commuting.OrbitData
open Torsor Module
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) (P : OrbitData k L G)
    [Group G] [Group W] [Fintype W] (V : P.Reparam W)
    [IsDomain (P.imageRing e)] (U : P.RegularAction)
attribute [local instance] projectedAlgebra Torsor.base
variable {r s : Coord e} (δ : P.t → k) (a₀ : P.t) (h₀ : δ a₀ ≠ 0)
    (hr : ∀ g a b, (P.projection e r).val (g,a,b) = δ a)
    (hs : ∀ g a b, (P.projection e s).val (g,a,b) = δ b)
    (t : P.imageRing e →ₗ[Coord e] Coord e)

def Reads (r : Coord e) (t : P.imageRing e →ₗ[Coord e] Coord e) : Prop :=
  ∀ {n : ℕ} {a : P.imageRing e},
    Rigid.Represents (P.weyl e V) t (P.projection e r ^ n) a →
    ∀ z, (P.projection e r).val z ≠ 0 → a.val z ≠ 0

include h₀ hr hs in
theorem pointwise_formula (hu : U.ConstantUnits)
    (D : Cover (localized r (P.weyl e V))) (E : Cover (localized s (P.weyl e V)))
    (ht : P.Reads e V r t) (ht' : P.Reads e V s t) :
    ∃ c : kˣ, Formula (P.weyl e V) t (algebraMap k (Coord e) c.val) := by
  have hn := P.first_nonzero e δ a₀ h₀ hr
  have h' : P.projection e s ≠ 0 := fun hz => h₀ (by rw [← hs 1 a₀ a₀,hz]; rfl)
  obtain ⟨n,x,p⟩ := Rigid.weight t D hn
  obtain ⟨m,y,q⟩ := Rigid.weight t E h'
  have hx (g : G) (a : P.t) (ha : δ a ≠ 0) (b : P.t) : x.val (g,a,b) ≠ 0 :=
    ht p _ (by rw [hr]; exact ha)
  have hy (g : G) (b : P.t) (hb : δ b ≠ 0) (a : P.t) : y.val (g,a,b) ≠ 0 :=
    ht' q _ (by rw [hs]; exact hb)
  have hxy (g : G) (a b : P.t) :
      x.val (g,a,b) * δ b ^ m = y.val (g,a,b) * δ a ^ n := by
    rw [← hs g a b,← hr g a b]
    exact congrArg (fun z : P.imageRing e => z.val (g,a,b)) (Rigid.glue D hn p q)
  obtain ⟨c,hc⟩ := P.row_scalar e U δ a₀ h₀ x y n m hx hy hxy hu
  have hxc : x = algebraMap (Coord e) (P.imageRing e) r ^ n *
      algebraMap k (P.imageRing e) c.val := by
    apply mul_left_cancel₀ hn
    apply Subtype.ext
    funext ⟨g,a,b⟩
    change (P.projection e r).val (g,a,b) * x.val (g,a,b) =
      (P.projection e r).val (g,a,b) * ((P.projection e r).val (g,a,b) ^ n * c.val)
    rw [hr]
    by_cases ha : δ a = 0
    · simp [ha]
    · rw [hc g a ha,mul_comm c.val]
  refine ⟨c,fun z => mul_left_cancel₀ (pow_ne_zero n hn) ?_⟩
  have hf (w : W) : P.weyl e V w (algebraMap k (P.imageRing e) c.val) =
      algebraMap k (P.imageRing e) c.val := rfl
  have he := p.sum z
  rw [hxc] at he
  change _ = P.projection e r ^ n * P.projection e (t z) at he
  change P.projection e r ^ n * P.projection e (t z) =
    _ * (P.projection e (Ideal.Quotient.mk _ (MvPolynomial.C c.val)) * _)
  rw [P.projection_constant,← he,mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul,map_mul,map_pow,AlgEquiv.commutes,hf]
  rfl

end
end Commuting.OrbitData
