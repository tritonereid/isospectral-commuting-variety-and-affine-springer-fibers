import Commuting.Parameter.Finite
import Mathlib.LinearAlgebra.Dual.Basis

/-! Polynomial coordinates on 𝔤² × 𝔱². The kernel of substitution is
exactly the vanishing ideal of the simultaneous Cartan parametrization. -/
namespace Commuting
open MvPolynomial
noncomputable section

abbrev FourCoordinates (ι κ k : Type*) [Field k] :=
  MvPolynomial ((ι ⊕ ι) ⊕ (κ ⊕ κ)) k

namespace OrbitData
variable {k L G ι κ : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G) (c : κ → (P.t →ₗ[k] k))

def fourMap : FourCoordinates ι κ k →ₐ[k] P.imageRing e :=
  aeval (Sum.elim (fun i => P.ambientProjection e (X i))
    (Sum.elim (fun j => P.leftForm e (c j)) (fun j => P.rightForm e (c j))))

theorem four_first (m : Ambient ι k) :
    P.fourMap e c (rename Sum.inl m) = P.ambientProjection e m := by
  have h : (P.fourMap e c).comp (rename Sum.inl) = P.ambientProjection e := by
    ext i
    rw [AlgHom.comp_apply,rename_X,fourMap,aeval_X]
    rfl
  exact DFunLike.congr_fun h m

theorem four_left (j : κ) : P.fourMap e c (X (.inr (.inl j))) = P.leftForm e (c j) := by
  rw [fourMap,aeval_X]
  rfl

theorem four_right (j : κ) : P.fourMap e c (X (.inr (.inr j))) = P.rightForm e (c j) := by
  rw [fourMap,aeval_X]
  rfl

def fourPoint (p : P.Param) : (ι ⊕ ι) ⊕ (κ ⊕ κ) → k :=
  Sum.elim (Sum.elim (⇑(e.repr (P.first p))) (⇑(e.repr (P.second p))))
    (Sum.elim (fun j => c j p.2.1) (fun j => c j p.2.2))

theorem four_eval (p : P.Param) (m : FourCoordinates ι κ k) :
    (P.fourMap e c m).val p = eval (P.fourPoint e c p) m := by
  let φ : P.imageRing e →ₐ[k] k := {
    __ := P.atParam e p
    commutes' := fun _ => rfl }
  have he : φ.comp (P.fourMap e c) = aeval (P.fourPoint e c p) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X]
    rcases i with (i|j|j)
    · rw [fourMap,aeval_X]
      change pairEval e (P.first p) (P.second p) (X i) = _
      rw [pairEval,aeval_X]
      rfl
    · rw [P.four_left]
      rfl
    · rw [P.four_right]
      rfl
  exact DFunLike.congr_fun he m

abbrev isoIdeal := RingHom.ker (P.fourMap e c)

theorem four_ideal (m : FourCoordinates ι κ k) :
    m ∈ P.isoIdeal e c ↔ ∀ p, eval (P.fourPoint e c p) m = 0 := by
  simp only [isoIdeal,RingHom.mem_ker,← four_eval]
  exact ⟨fun h p => congrArg (fun r : P.imageRing e => r.val p) h,
    fun h => Subtype.ext (funext h)⟩

theorem four_radical : (P.isoIdeal e c).IsRadical := by
  intro x hx
  obtain ⟨n,hn⟩ := hx
  rw [four_ideal] at hn ⊢
  intro p
  by_contra h
  exact pow_ne_zero n h ((map_pow (eval (P.fourPoint e c p)) x n).symm.trans (hn p))

theorem four_prime [IsDomain (P.imageRing e)] : (P.isoIdeal e c).IsPrime :=
  RingHom.ker_isPrime _

variable [Fintype κ]

theorem four_surjective (span : ∀ l : P.t →ₗ[k] k, ∃ s : κ → k, ∑ i, s i • c i = l) :
    Function.Surjective (P.fourMap e c) := by
  let B := (P.fourMap e c).range
  suffices h : ∀ z, z ∈ B.toSubring from h
  apply P.generated
  · intro a
    obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl m,P.four_first e c m⟩
  · intro l
    obtain ⟨s,rfl⟩ := span l
    change P.leftForm e _ ∈ B
    rw [map_sum]
    apply B.sum_mem
    intro i _
    rw [map_smul]
    exact B.smul_mem ⟨_,P.four_left e c i⟩ _
  · intro l
    obtain ⟨s,rfl⟩ := span l
    change P.rightForm e _ ∈ B
    rw [map_sum]
    apply B.sum_mem
    intro i _
    rw [map_smul]
    exact B.smul_mem ⟨_,P.four_right e c i⟩ _

variable (t : Module.Basis κ k P.t)

theorem four_basis : Function.Surjective (P.fourMap e t.coord) := by
  classical
  apply P.four_surjective
  intro l
  refine ⟨⇑(t.dualBasis.repr l),?_⟩
  have he : t.coord = ⇑t.dualBasis := by
    funext i
    apply LinearMap.ext
    intro x
    exact (t.dualBasis_apply i x).symm
  rw [he]
  exact t.dualBasis.sum_repr l

def reducedClosure :
    (FourCoordinates ι κ k ⧸ P.isoIdeal e t.coord) ≃ₐ[k] P.imageRing e :=
  Ideal.quotientKerAlgEquivOfSurjective (P.four_basis e t)

end OrbitData
end
end Commuting
