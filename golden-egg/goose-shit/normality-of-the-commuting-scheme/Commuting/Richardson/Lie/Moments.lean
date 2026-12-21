import Commuting.Richardson.Lie.Differential
import Commuting.Richardson.Stable

/-! Polynomial syzygies obtained from powers of the first adjoint matrix. -/
namespace Commuting.Richardson
open Module MvPolynomial
noncomputable section
universe u
variable {k L ι R S : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S]

def moment (x : ι → R) (j : ℕ) : Dual R (ι → R) where
  toFun v := ((mat e x)^j * mat e v).trace
  map_add' v w := by rw [map_add,mul_add,Matrix.trace_add]
  map_smul' c v := by rw [map_smul,mul_smul_comm,Matrix.trace_smul]; rfl

def row (x : ι → R) (j : ℕ) (i : ι) : R := moment e x j (Pi.single i 1)

theorem dot_row (x v : ι → R) (j : ℕ) :
    (row e x j) ⬝ᵥ v = ((mat e x)^j * mat e v).trace := by
  change _ = moment e x j v
  have he : ∑ i, v i • (Pi.single i 1 : ι → R) = v := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem map_row (φ : R →ₐ[k] S) (x : ι → R) (j : ℕ) :
    φ ∘ row e x j = row e (φ ∘ x) j := by
  funext i
  change φ.toRingHom (((mat e x)^j * mat e (Pi.single i 1 : ι → R)).trace) = _
  rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,map_mul,map_pow,specialize_mat,
    specialize_mat]
  have h : φ ∘ (Pi.single i 1 : ι → R) = (Pi.single i 1 : ι → S) := by
    ext l
    simp [Pi.single_apply,apply_ite φ]
  rw [h]; rfl

theorem row_zero [Infinite k] (x y : ι → R) (j : ℕ) :
    row e x j ⬝ᵥ br e x y = 0 := by
  rw [dot_row,mat_lie,mul_sub,Matrix.trace_sub,sub_eq_zero,
    Matrix.trace_mul_cycle' _ (mat e y) (mat e x),← mul_assoc,← mul_assoc,
    ((Commute.refl (mat e x)).pow_right j).eq]

omit [DecidableEq ι] in
theorem br_eq : br e (firstX ι k) (secondX ι k) = equation e := by
  funext i
  have he : (aeval (Sum.elim (firstX ι k) (secondX ι k)) : Ambient ι k →ₐ[k] Ambient ι k) =
      AlgHom.id k _ := by
    apply algHom_ext
    intro l
    rw [aeval_X]
    cases l <;> rfl
  rw [← eval_eq,he]; rfl

section Point
variable {F M I K : Type u} [Field F] [LieRing M] [LieAlgebra F M]
    [Fintype I] [DecidableEq I] [Infinite F] [Field K] [Algebra F K]
    (b : Basis I F M) (x y : I → K)

set_option maxHeartbeats 700000 in
theorem moment_relation (j : ℕ) :
    row b x j ∈ constantPart x (Relations (Sum.elim x y) (equation b)) F := by
  have specialize (i : I) : aeval x (row b (X : I → MvPolynomial I F) j i) = row b x j i := by
    have he : (aeval x : MvPolynomial I F →ₐ[F] K) ∘ X = x := by funext i; simp
    have hm := map_row b (aeval x : MvPolynomial I F →ₐ[F] K) X j
    rw [he] at hm
    exact congrFun hm i
  apply horizontal
  · let φ : Ambient I F →ₐ[F] K := aeval (Sum.elim x y)
    have he := map_row b φ (firstX I F) j
    rw [pair_first] at he
    refine Submodule.subset_span ⟨row b (firstX I F) j,?_,fun i => congrFun he i⟩
    rw [← br_eq]
    exact row_zero b _ _ j
  · intro d hd
    funext i
    change d (row b x j i) = 0
    rw [← specialize i,chain,hd]
    change _ ⬝ᵥ (0 : I → K) = 0
    rw [dotProduct_zero]
end Point
end
end Commuting.Richardson
