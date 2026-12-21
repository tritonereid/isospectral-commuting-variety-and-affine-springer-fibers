import Commuting.Extraction
import Commuting.BigEquiv

namespace Commuting
open DirectSum
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
  (e : Module.Basis ι k L)

theorem scalar_degree_zero (r : k) : algebraMap k (Coord e) r ∈ biPiece e 0 :=
  ⟨MvPolynomial.C r,MvPolynomial.isWeightedHomogeneous_C biweight r,rfl⟩

def eigenvalue (u v : kˣ) (i : ℕ × ℕ) : k := (u : k)^i.1 * (v : k)^i.2

theorem degree_scale (u v : kˣ) (i : ℕ × ℕ) (x : Coord e) (hx : x ∈ biPiece e i) :
    dilation e u v x ∈ biPiece e i := by
  rw [dilation_bi e u v hx,Algebra.smul_def]
  simpa only [zero_add] using SetLike.GradedMul.mul_mem
    (scalar_degree_zero e (eigenvalue u v i)) hx

variable [CharZero k]

theorem separate {i j : ℕ × ℕ}
    (h : ∀ u v : kˣ, eigenvalue u v i = eigenvalue u v j) : i = j := by
  apply Prod.ext
  · apply two_injective (k := k)
    simpa [eigenvalue] using h (two k) 1
  · apply two_injective (k := k)
    simpa [eigenvalue] using h 1 (two k)

theorem degree_iff (i : ℕ × ℕ) (x : Coord e) :
    x ∈ biPiece e i ↔ ∀ u v : kˣ, dilation e u v x = eigenvalue u v i • x := by
  classical
  refine ⟨fun hx u v => dilation_bi e u v hx, fun he => ?_⟩
  have support (j : ℕ × ℕ) (hj : (decompose (biPiece e) x j : Coord e) ≠ 0) : j = i := by
    apply separate (k := k)
    intro u v
    let y := decompose (biPiece e) x j
    apply smul_left_injective k hj
    have eq := component_natural (biPiece e) (biPiece e) (dilation e u v).toRingEquiv.toRingHom
      (degree_scale e u v) j x
    change dilation e u v y = (decompose (biPiece e) (dilation e u v x) j : Coord e) at eq
    rw [dilation_bi e u v y.property,he,Algebra.smul_def (eigenvalue u v i),
      coe_decompose_mul_of_left_mem_zero _ (scalar_degree_zero e _)] at eq
    change eigenvalue u v j • (y : Coord e) = eigenvalue u v i • (y : Coord e)
    rw [Algebra.smul_def (eigenvalue u v i)]
    exact eq
  conv_rhs => rw [← sum_support_decompose (biPiece e) x]
  apply AddSubgroup.sum_mem
  intro j hj
  have h : j = i := support j (fun hz => (DFinsupp.mem_support_iff.mp hj) (Subtype.ext hz))
  subst j
  exact (decompose (biPiece e) x i).property

variable {B : Type*} [CommRing B] [Algebra (Coord e) B]

def hasWeight (T : kˣ × kˣ →* (B ≃+* B)) (i : ℕ × ℕ) (b : B) : Prop :=
  ∀ u v : kˣ, T (u,v) b = algebraMap (Coord e) B (algebraMap k (Coord e) (eigenvalue u v i)) * b

theorem weight_iff (T : kˣ × kˣ →* (B ≃+* B))
    (comm : ∀ u v x, T (u,v) (algebraMap (Coord e) B x) = algebraMap _ _ (dilation e u v x))
    (inj : Function.Injective (algebraMap (Coord e) B)) (i : ℕ × ℕ) (x : Coord e) :
    hasWeight e T i (algebraMap (Coord e) B x) ↔ x ∈ biPiece e i := by
  rw [degree_iff,hasWeight]
  exact forall_congr' fun u => forall_congr' fun v => by
    rw [comm,← map_mul,inj.eq_iff,Algebra.smul_def]

end
end Commuting
