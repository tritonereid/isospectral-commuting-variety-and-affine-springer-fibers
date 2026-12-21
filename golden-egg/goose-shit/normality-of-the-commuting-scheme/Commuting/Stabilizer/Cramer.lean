import Commuting.Chevalley.Affine
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Coordinates of the solution of a regular family of linear systems
are rational functions. A finite-valued coordinate on the invertibility
locus is constant when the coefficient algebra is integral. -/
namespace Commuting.Stabilizer
open Matrix Module Flag
noncomputable section
variable {k L G V ι W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {A : Adjoint k L G} (U : A.Affine) [AddCommGroup V] [Module k V]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (v : Basis ι k V)
    (T : G → V →ₗ[k] L) (y : G → L)
    (hT : ∀ z : V, ∀ l : Dual k L, (fun g => l (T g z)) ∈ U.O)
    (hy : ∀ l : Dual k L, (fun g => l (y g)) ∈ U.O)

def matrix (hT : ∀ z : V, ∀ l : Dual k L, (fun g => l (T g z)) ∈ U.O) :
    Matrix ι ι U.O := fun i j => ⟨_,hT (v j) (e.coord i)⟩

def column (hy : ∀ l : Dual k L, (fun g => l (y g)) ∈ U.O) :
    ι → U.O := fun i => ⟨_,hy (e.coord i)⟩

theorem matrix_eval (g : G) :
    (U.atGroup g).toRingHom.mapMatrix (matrix U e v T hT) =
      LinearMap.toMatrix v e (T g) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

def solution (l : Dual k V) : U.O :=
  ∑ i, ((matrix U e v T hT).adjugate *ᵥ column U e y hy) i * algebraMap k _ (l (v i))

theorem solution_eq (l : Dual k V) (g : G) (z : V) (hz : T g z = y g) :
    U.atGroup g (solution U e v T y hT hy l) =
      U.atGroup g (matrix U e v T hT).det * l z := by
  let f := (U.atGroup g).toRingHom
  let M := matrix U e v T hT
  let c := column U e y hy
  have hc : f ∘ c = (f.mapMatrix M) *ᵥ ⇑(v.repr z) := by
    unfold M
    rw [matrix_eval,LinearMap.toMatrix_mulVec_repr,hz]
    rfl
  have he (i : ι) : U.atGroup g ((M.adjugate *ᵥ c) i) = f M.det * v.repr z i := by
    change f _ = _
    rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate,hc,
      mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,← RingHom.map_det]; rfl
  have hl : ∑ i, v.repr z i * l (v i) = l z :=
    by simpa only [map_sum,map_smul,smul_eq_mul] using congrArg l (v.sum_repr z)
  change U.atGroup g (∑ i, (M.adjugate *ᵥ c) i * algebraMap k _ (l (v i))) = f M.det * l z
  rw [map_sum,← hl,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,he,AlgHom.commutes,Algebra.algebraMap_self_apply,mul_assoc]

variable [Fintype W] (s : W → k)

theorem finite_values (n d : U.O) (hd : d ≠ 0)
    (h : ∀ g, U.atGroup g d ≠ 0 → ∃ w, U.atGroup g n = U.atGroup g d * s w) :
    ∃ w, n = d * algebraMap k U.O (s w) := by
  have he : d * ∏ w, (n - d * algebraMap k U.O (s w)) = 0 := by
    apply Subtype.ext
    funext g
    change U.atGroup g (d * ∏ w, (n - d * algebraMap k U.O (s w))) = 0
    rw [map_mul,map_prod]
    by_cases hn : U.atGroup g d = 0
    · rw [hn,zero_mul]
    obtain ⟨w,hw⟩ := h g hn
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by
      rw [map_sub,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,hw,sub_self])
  obtain ⟨w,_,hw⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hd)
  exact ⟨w,sub_eq_zero.mp hw⟩

include e v hT hy in
theorem constant (l : Dual k V)
    (fin : ∀ (g : G) (z : V), T g z = y g → ∃ w, l z = s w)
    (a b : G) (ha : Function.Bijective (T a)) (hb : Function.Bijective (T b))
    (x z : V) (hx : T a x = y a) (hz : T b z = y b) : l x = l z := by
  let n := solution U e v T y hT hy l
  let d := (matrix U e v T hT).det
  have unit (g : G) : IsUnit (U.atGroup g d) ↔ IsUnit (LinearMap.toMatrix v e (T g)).det := by
    change IsUnit ((U.atGroup g).toRingHom (matrix U e v T hT).det) ↔ _
    rw [RingHom.map_det,matrix_eval]
  have ne (g : G) (hg : Function.Bijective (T g)) : U.atGroup g d ≠ 0 :=
    ((unit g).mpr ((LinearEquiv.ofBijective _ hg).isUnit_det v e)).ne_zero
  have hd : d ≠ 0 := fun h => ne a ha (by rw [h,map_zero])
  obtain ⟨w,hw⟩ := finite_values U s n d hd (by
    intro g h
    let f := LinearEquiv.ofIsUnitDet ((unit g).mp (isUnit_iff_ne_zero.mpr h))
    have he : T g (f.symm (y g)) = y g := f.apply_symm_apply _
    obtain ⟨w,hw⟩ := fin g _ he
    exact ⟨w,(solution_eq U e v T y hT hy l g _ he).trans (congrArg (_ * ·) hw)⟩)
  have key (g : G) (hg : Function.Bijective (T g)) (r : V) (hr : T g r = y g) : l r = s w := by
    apply mul_left_cancel₀ (ne g hg)
    have hs : U.atGroup g n = U.atGroup g d * l r := solution_eq _ _ _ _ _ _ _ _ _ _ hr
    rw [← hs,hw,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply]
  exact (key a ha x hx).trans (key b hb z hz).symm
end
end Commuting.Stabilizer
