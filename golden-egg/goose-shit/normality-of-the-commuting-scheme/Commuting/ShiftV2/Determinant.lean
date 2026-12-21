import Commuting.ShiftV2.Relative
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Determinants in a short exact sequence and the induced action on top forms. -/
namespace Commuting.ShiftV2
open Module Exterior
noncomputable section
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem det_split {S T : Type u} [AddCommGroup S] [Module k S] [FiniteDimensional k S]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T] (E : (S × T) ≃ₗ[k] V)
    (f : V →ₗ[k] V) (g : S →ₗ[k] S) (h : T →ₗ[k] T)
    (hg : ∀ x, f (E (x,0)) = E (g x,0)) (hh : ∀ x, (E.symm (f x)).2 = h (E.symm x).2) :
    LinearMap.det f = LinearMap.det g * LinearMap.det h := by
  classical
  let b := finBasis k S
  let c := finBasis k T
  let a := (b.prod c).map E
  let F := LinearMap.toMatrix a a f
  have ef : F = Matrix.fromBlocks (LinearMap.toMatrix b b g) F.toBlocks₁₂ 0
      (LinearMap.toMatrix c c h) := by
    ext (i|i) (j|j)
    · simp [F,a,LinearMap.toMatrix_apply,hg]
    · rfl
    · simp [F,a,LinearMap.toMatrix_apply,hg]
    · simp [F,a,LinearMap.toMatrix_apply,hh]
  rw [← LinearMap.det_toMatrix a]
  change F.det = _
  rw [ef,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

theorem det_sequence (P : Submodule k V) (f : V →ₗ[k] V) (g : P →ₗ[k] P)
    (h : (V ⧸ P) →ₗ[k] V ⧸ P) (hg : ∀ x : P, f x = g x)
    (hh : ∀ x, P.mkQ (f x) = h (P.mkQ x)) :
    LinearMap.det f = LinearMap.det g * LinearMap.det h := by
  classical
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let E := ((LinearEquiv.refl k P).prodCongr (P.quotientEquivOfIsCompl Q hQ)).trans
    (P.prodEquivOfIsCompl Q hQ)
  have hE (x : P) : E (x,0) = x := by simp [E]
  have hQ' (x) : P.mkQ (E x) = x.2 := by
    rw [show E x = (x.1 : V) + (P.quotientEquivOfIsCompl Q hQ x.2 : V) from rfl,
      map_add,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero P).mpr x.1.property,zero_add]
    exact Submodule.mk_quotientEquivOfIsCompl_apply P Q hQ _
  have hE' (x) : (E.symm x).2 = P.mkQ x := by rw [← hQ' (E.symm x),E.apply_symm_apply]
  exact det_split E f g h (fun x => by rw [hE,hE,hg]) (fun x => by rw [hE',hE',hh])

theorem det_dual (g : V →ₗ[k] V) : LinearMap.det g.dualMap = LinearMap.det g := by
  let b := finBasis k V
  change LinearMap.det (Dual.transpose (R := k) g) = _
  rw [← LinearMap.det_toMatrix b.dualBasis,LinearMap.toMatrix_transpose,
    Matrix.det_transpose,LinearMap.det_toMatrix]

omit [FiniteDimensional k V] in
theorem top_action {n : ℕ} (b : Basis (Fin n) k V) (f : V →ₗ[k] V) (x : LocalTerm k V n) :
    restriction f n x = LinearMap.det f • x := by
  let t := (normalized b).topLine
  let v := exteriorPower.ιMulti k n b
  have hv : t v = 1 := normalized_basis b
  have h : t x • v = x := t.injective (by rw [map_smul,hv,smul_eq_mul,mul_one])
  have he : restriction f n v = LinearMap.det f • v := by
    apply t.injective
    have hm : restriction f n v = exteriorPower.ιMulti k n (f ∘ b) :=
      Subtype.ext (ExteriorAlgebra.map_apply_ιMulti f b)
    rw [hm,map_smul,hv,smul_eq_mul,mul_one]
    let w := t.toLinearMap.compAlternatingMap (exteriorPower.ιMulti k n)
    change w (f ∘ b) = _
    rw [w.eq_smul_basis_det b,AlternatingMap.smul_apply,show w b = 1 from hv,
      one_smul,b.det_comp,b.det_self,mul_one]
  rw [← h,map_smul,he,smul_comm]

end
end Commuting.ShiftV2
