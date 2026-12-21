import Commuting.LemmaThree.Rows
import Commuting.LemmaThree.Weight
import Commuting.Etale.Cartan

/-! The trace formula is an equality of functions on the scheme, after
pullback to the reduced isospectral variety. On either open D(d) the
pullback is injective. -/
namespace Commuting.OrbitData
open Torsor Module
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) (P : OrbitData k L G)
    [Group G] [Group W] [Fintype W] (V : P.Reparam W) (U : P.RegularAction)
    {t : P.imageRing e →ₗ[Coord e] Coord e} {r s : Coord e}

omit [Group G] [IsAlgClosed k] in
theorem weight_nonzero (p : Weight (P.weyl e V) t r) (z : P.Param)
    (h : (P.projection e r).val z ≠ 0) : p.a.val z ≠ 0 := by
  obtain ⟨m,b,hb⟩ := p.invertible
  have he : p.a.val z * b.val z = (P.projection e r).val z ^ m :=
    congrArg (fun a : P.imageRing e => a.val z) hb
  exact left_ne_zero_of_mul (he.symm ▸ pow_ne_zero m h)

variable [IsDomain (P.imageRing e)] (δ : P.t → k) (a₀ : P.t) (h₀ : δ a₀ ≠ 0)
    (hr : ∀ g a b, (P.projection e r).val (g,a,b) = δ a)
    (hs : ∀ g a b, (P.projection e s).val (g,a,b) = δ b)

include h₀ hr in
omit [IsAlgClosed k] [IsDomain (P.imageRing e)] in
theorem first_nonzero : P.projection e r ≠ 0 := by
  intro h
  apply h₀
  rw [← hr 1 a₀ a₀,h]
  rfl

attribute [local instance] Torsor.base
include h₀ hr hs in
theorem scalar_weight (hu : U.ConstantUnits)
    (D : Cover (localized r (P.weyl e V)))
    (p : Weight (P.weyl e V) t r) (q : Weight (P.weyl e V) t s) :
    ∃ c : kˣ, p.a = P.projection e r ^ p.n * algebraMap k (P.imageRing e) c.val := by
  have h := P.first_nonzero e δ a₀ h₀ hr
  have hg := glue D h p q
  have hx (g : G) (a : P.t) (ha : δ a ≠ 0) (b : P.t) : p.a.val (g,a,b) ≠ 0 :=
    P.weight_nonzero e V p _ (by rw [hr]; exact ha)
  have hy (g : G) (b : P.t) (hb : δ b ≠ 0) (a : P.t) : q.a.val (g,a,b) ≠ 0 :=
    P.weight_nonzero e V q _ (by rw [hs]; exact hb)
  have hxy (g : G) (a b : P.t) :
      p.a.val (g,a,b) * δ b ^ q.n = q.a.val (g,a,b) * δ a ^ p.n := by
    rw [← hs g a b,← hr g a b]
    exact congrArg (fun z : P.imageRing e => z.val (g,a,b)) hg
  obtain ⟨c,hc⟩ := P.row_scalar e U δ a₀ h₀ p.a q.a p.n q.n hx hy hxy hu
  refine ⟨c,mul_left_cancel₀ h ?_⟩
  apply Subtype.ext
  funext ⟨g,a,b⟩
  let z := (g,a,b)
  change (P.projection e r).val z * p.a.val z =
    (P.projection e r).val z * ((P.projection e r).val z ^ p.n * c.val)
  unfold z
  rw [hr]
  by_cases ha : δ a = 0
  · simp [ha]
  · rw [hc g a ha,mul_comm c.val]

include h₀ hr hs in
theorem formula (hu : U.ConstantUnits)
    (D : Cover (localized r (P.weyl e V))) (E : Cover (localized s (P.weyl e V)))
    (ht : PerfectAt r t) (ht' : PerfectAt s t) :
    ∃ c : kˣ, ∀ x, P.projection e (t x) = algebraMap k (P.imageRing e) c.val *
      ∑ w, P.weyl e V w x := by
  have h := P.first_nonzero e δ a₀ h₀ hr
  have h' : P.projection e s ≠ 0 := fun hz => h₀ (by rw [← hs 1 a₀ a₀,hz]; rfl)
  obtain ⟨p⟩ := choose_weight D h ht
  obtain ⟨q⟩ := choose_weight E h' ht'
  obtain ⟨c,hc⟩ := P.scalar_weight e V U δ a₀ h₀ hr hs hu D p q
  refine ⟨c,fun x => mul_left_cancel₀ (pow_ne_zero p.n h) ?_⟩
  have hf (w : W) : P.weyl e V w (algebraMap k (P.imageRing e) c.val) =
      algebraMap k (P.imageRing e) c.val := rfl
  have he := p.sum x
  rw [hc] at he
  change _ = P.projection e r ^ p.n * P.projection e (t x) at he
  rw [← he,mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change P.weyl e V w (algebraMap (Coord e) (P.imageRing e) r ^ p.n * (algebraMap k (P.imageRing e) c.val * x)) = _
  rw [map_mul,map_mul,map_pow,AlgEquiv.commutes,hf]
  rfl
end
end Commuting.OrbitData
