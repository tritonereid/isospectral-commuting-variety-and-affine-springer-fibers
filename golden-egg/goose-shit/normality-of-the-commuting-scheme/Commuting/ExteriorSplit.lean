import Commuting.FlagIdeal
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod

namespace Commuting.Exterior
noncomputable section
open scoped TensorProduct
open ExteriorAlgebra
universe u
variable {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]

/-- A local splitting of the dual Borel sequence. -/
structure Splitting (R T N M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N] where
  e : (T × N) ≃ₗ[R] M

namespace Splitting
variable (D : Splitting R T N M)

def a : T →ₗ[R] M := D.e.toLinearMap.comp (LinearMap.inl _ _ _)
def s : N →ₗ[R] M := D.e.toLinearMap.comp (LinearMap.inr _ _ _)
def p : M →ₗ[R] N := (LinearMap.snd _ _ _).comp D.e.symm.toLinearMap

theorem section_p : Function.RightInverse D.s D.p := by
  intro n
  change (D.e.symm (D.e (0,n))).2 = n
  rw [D.e.symm_apply_apply]

theorem exact : LinearMap.range D.a = LinearMap.ker D.p := by
  ext m
  change (∃ t, D.e (t,0) = m) ↔ (D.e.symm m).2 = 0
  constructor
  · rintro ⟨t,rfl⟩
    rw [D.e.symm_apply_apply]
  · intro h
    exact ⟨(D.e.symm m).1,by rw [← h,Prod.mk.eta,D.e.apply_symm_apply]⟩

private def isometry : ((0 : QuadraticForm R T).prod (0 : QuadraticForm R N)).IsometryEquiv
    (0 : QuadraticForm R M) :=
  ⟨D.e,fun _ => (zero_add (0 : R)).symm⟩

/-- Exterior algebra of a split sum, with the Koszul sign in
multiplication accounted for by the graded tensor product. -/
def tensorIso : ExteriorAlgebra R T ⊗[R] ExteriorAlgebra R N ≃ₗ[R] ExteriorAlgebra R M :=
  (GradedTensorProduct.of R (CliffordAlgebra.evenOdd (0 : QuadraticForm R T))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R N))).trans
    (((CliffordAlgebra.prodEquiv _ _).symm.trans
      (CliffordAlgebra.equivOfIsometry D.isometry)).toLinearEquiv)

theorem tensorIso_pure (x : ExteriorAlgebra R T) (y : ExteriorAlgebra R N) :
    D.tensorIso (x ⊗ₜ[R] y) = ExteriorAlgebra.map D.a x * ExteriorAlgebra.map D.s y := by
  let Q := (0 : QuadraticForm R T)
  let U := (0 : QuadraticForm R N)
  change CliffordAlgebra.map D.isometry.toIsometry
    (CliffordAlgebra.toProd Q U (x ᵍ⊗ₜ[R] y)) = _
  rw [CliffordAlgebra.toProd,GradedTensorProduct.lift_tmul,map_mul,
    ← AlgHom.comp_apply,← AlgHom.comp_apply (CliffordAlgebra.map D.isometry.toIsometry),
    CliffordAlgebra.map_comp_map,CliffordAlgebra.map_comp_map]
  rfl

open DirectSum

def piece (R T : Type u) [CommRing R] [AddCommGroup T] [Module R T] (j : ℕ) :
    ExteriorAlgebra R T →ₗ[R] ⋀[R]^j T :=
  (DirectSum.component R ℕ (fun n => ↥(⋀[R]^n T)) j).comp
    (decomposeLinearEquiv (fun n => ⋀[R]^n T)).toLinearMap

theorem piece_eq (j : ℕ) (x : ⋀[R]^j T) : piece R T j x.val = x :=
  Subtype.ext (decompose_of_mem_same (fun n => ⋀[R]^n T) x.property)

theorem piece_zero {j i : ℕ} (h : i ≠ j) {x : ExteriorAlgebra R T} (hx : x ∈ ⋀[R]^i T) :
    piece R T j x = 0 :=
  Subtype.ext (decompose_of_mem_ne (fun n => ⋀[R]^n T) hx h)

/-- Project to the part with exactly j Cartan factors. -/
def scan (j : ℕ) : ExteriorAlgebra R M →ₗ[R] (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N :=
  (TensorProduct.map (piece R T j) LinearMap.id).comp D.tensorIso.symm.toLinearMap

def insert (j : ℕ) : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R M :=
  D.tensorIso.toLinearMap.comp (TensorProduct.map (⋀[R]^j T).subtype LinearMap.id)

theorem scan_pure (j : ℕ) (x : ExteriorAlgebra R T) (y : ExteriorAlgebra R N) :
    D.scan j (ExteriorAlgebra.map D.a x * ExteriorAlgebra.map D.s y) =
      piece R T j x ⊗ₜ[R] y := by
  rw [← D.tensorIso_pure]
  change TensorProduct.map (piece R T j) LinearMap.id (D.tensorIso.symm _) = _
  rw [D.tensorIso.symm_apply_apply,TensorProduct.map_tmul,LinearMap.id_apply]

theorem insert_pure (j : ℕ) (x : ⋀[R]^j T) (y : ExteriorAlgebra R N) :
    D.insert j (x ⊗ₜ[R] y) = ExteriorAlgebra.map D.a x.val * ExteriorAlgebra.map D.s y := by
  change D.tensorIso (TensorProduct.map _ _ _) = _
  rw [TensorProduct.map_tmul,D.tensorIso_pure]
  rfl

theorem scan_insert (j : ℕ) (t : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N) :
    D.scan j (D.insert j t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y => rw [D.insert_pure,D.scan_pure,piece_eq]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
end Splitting
end
end Commuting.Exterior
