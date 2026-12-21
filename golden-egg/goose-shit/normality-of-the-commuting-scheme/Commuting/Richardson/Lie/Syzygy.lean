import Commuting.Richardson.Lie.Identity
import Commuting.Richardson.Lie.Moments

/-! The extra syzygy from the second element, and the constant syzygies
accounting for the centre. -/
namespace Commuting.Richardson
open Module MvPolynomial Reductive LieAlgebra
noncomputable section
universe u
variable {k L ι K : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) [Field K] [Algebra k K] (x y : ι → K)

theorem d_dualVec (F : LinearMap.BilinForm k L) (d : Derivation k K K) :
    values (dualVec e F y) k d = dualVec e F (values y k d) := by
  funext i
  change d (dualVec e F y i) = _
  rw [dualVec_apply,dualVec_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero]; rfl

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [HasCentralRadical k L]

abbrev allRel := Relations (Sum.elim x y) (equation e)
abbrev fixedRel := constantPart x (allRel e x y) k

theorem extra : dualVec e (form k L) y ∈ allRel e x y := by
  let ℓ := dualVec e (form k L) (secondX ι k)
  have he : ℓ ⬝ᵥ equation e = 0 := by
    apply pairs_ext e
    intro u v
    let φ : Ambient ι k →ₐ[k] k := aeval (Sum.elim (e.equivFun u) (e.equivFun v))
    change φ.toRingHom (ℓ ⬝ᵥ equation e) = φ.toRingHom 0
    rw [map_zero,RingHom.map_dotProduct]
    change (φ ∘ dualVec e (form k L) (secondX ι k)) ⬝ᵥ (φ ∘ equation e) = 0
    have hq : φ ∘ equation e = e.equivFun ⁅u,v⁆ := funext fun i => equation_eval e u v i
    rw [map_dualVec,pair_second,hq,dot_repr,form_zero]
  have h := relation (Sum.elim x y) (equation e) ℓ he
  let φ : Ambient ι k →ₐ[k] K := aeval (Sum.elim x y)
  change φ ∘ dualVec e (form k L) (secondX ι k) ∈ allRel e x y at h
  rwa [map_dualVec,pair_second] at h

theorem central_relation (i : ι) :
    (fun j => algebraMap k K (centerForm k L (e j) (e i))) ∈ fixedRel e x y := by
  let ℓ := fun j => centerForm k L (e j) (e i)
  apply horizontal
  · have he : (∑ j, C (ℓ j) * equation e j) = 0 := by
      apply pairs_ext e
      intro u v
      rw [map_sum,map_zero]
      simp only [map_mul,show ∀ c, pairEval e u v (C c) = c from fun c => by simp [pairEval],
        equation_eval]
      have hv := dualVec_repr e (centerForm k L) ⁅u,v⁆ i
      rw [dualVec_apply,center_zero] at hv
      simp only [Algebra.algebraMap_self_apply] at hv
      exact hv
    exact Submodule.subset_span ⟨fun j => C (ℓ j),he,fun j => aeval_C _ _⟩
  intro d _
  exact funext fun j => Derivation.map_algebraMap d (ℓ j)

theorem central_ann {v : ι → K} (h : ∀ l ∈ fixedRel e x y, l ⬝ᵥ v = 0) :
    dualVec e (centerForm k L) v = 0 := funext fun i => h _ (central_relation e x y i)

variable [DecidableEq ι] [CharZero K] [IsAlgClosed K]

theorem trace_orthogonal (d : Derivation k K K)
    (h : ∀ l ∈ fixedRel e x y, l ⬝ᵥ values x k d = 0)
    (w : ι → K) (hw : w ∈ centralizer e (x := x)) :
    dualVec e (form k L) (values x k d) ⬝ᵥ w = 0 := by
  have hz := central_ann e x y h
  rw [centerForm,dual_sub,sub_eq_zero] at hz
  rw [hz,trace_dot,Matrix.trace_mul_comm]
  apply trace_adj e x w d hw
  intro j
  rw [← dot_row]
  exact h _ (moment_relation e x y j)

end
end Commuting.Richardson
