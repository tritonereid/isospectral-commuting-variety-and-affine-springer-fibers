import Commuting.DepthProof.Excess

/-! Splitting off the exterior degree. -/
namespace Commuting.Excess
open Exterior ExteriorAlgebra Module TensorProduct MvPolynomial
open Exterior.Splitting
noncomputable section
universe u
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

abbrev V (R I M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) :=
  Pol R I ⊗[R] ↥(⋀[R]^n M)

def forget (n : ℕ) : V R I M n →ₗ[R] Total R I M :=
  TensorProduct.map LinearMap.id (⋀[R]^n M).subtype

def take (n : ℕ) : Total R I M →ₗ[R] V R I M n :=
  TensorProduct.map LinearMap.id (piece R M n)

theorem forget_pure (n : ℕ) (f : Pol R I) (x : ⋀[R]^n M) :
    forget n (f ⊗ₜ[R] x) = f ⊗ₜ[R] x.val := by rw [forget,TensorProduct.map_tmul]; rfl

theorem take_pure (n : ℕ) (f : Pol R I) (x : ExteriorAlgebra R M) :
    take n (f ⊗ₜ[R] x) = f ⊗ₜ[R] piece R M n x := by rw [take,TensorProduct.map_tmul]; rfl

theorem take_forget (n : ℕ) (x : V R I M n) : take n (forget n x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul f a => rw [forget_pure,take_pure,piece_eq]

theorem forget_injective (n : ℕ) : Function.Injective (forget (R := R) (I := I) (M := M) n) :=
  Function.LeftInverse.injective (take_forget n)

theorem contraction_zero (d : Dual R M) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) :
    contraction d x = 0 := by
  rw [exteriorPower,pow_zero,Submodule.mem_one] at hx
  obtain ⟨r,rfl⟩ := hx
  exact CliffordAlgebra.contractLeft_algebraMap _ d r

theorem piece_contraction (n : ℕ) (d : Dual R M) (x : ExteriorAlgebra R M) :
    piece R M n (contraction d x) = differential d n (piece R M (n+1) x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun n => ⋀[R]^n M) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | @homogeneous i x =>
    by_cases e : i = n+1
    · subst i
      rw [piece_eq]
      exact piece_eq _ (differential d n x)
    rw [piece_zero e x.property,map_zero]
    cases i with
    | zero => rw [contraction_zero d x.property,map_zero]
    | succ i => exact piece_zero (show i ≠ n by omega) (lowers d x.property)

namespace Family
variable (P : Family R I M) [Fintype I]

def delta (n : ℕ) : V R I M (n+1) →ₗ[R] V R I M n :=
  ∑ i, TensorProduct.map (LinearMap.mul R _ (X i)) (differential (P.coord i) n)

theorem delta_pure (n : ℕ) (f : Pol R I) (x : ⋀[R]^(n+1) M) :
    P.delta n (f ⊗ₜ[R] x) = ∑ i, (X i * f) ⊗ₜ[R] differential (P.coord i) n x := by
  simp only [delta,LinearMap.sum_apply,TensorProduct.map_tmul]
  rfl

theorem forget_delta (n : ℕ) (x : V R I M (n+1)) :
    forget n (P.delta n x) = P.d (forget (n+1) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul f x =>
    rw [delta_pure,map_sum,forget_pure,d_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [forget_pure,step_pure]; rfl

theorem take_d (n : ℕ) (x : Total R I M) : take n (P.d x) = P.delta n (take (n+1) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul f x =>
    rw [d_apply,map_sum,take_pure,delta_pure]
    exact Finset.sum_congr rfl fun i _ => by rw [step_pure,take_pure,piece_contraction]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 450000 in
theorem d_zero (x : V R I M 0) : P.d (forget 0 x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero,LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add,LinearMap.map_add,hx,hy,add_zero]
  | tmul f x =>
    rw [forget_pure,d_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [step_pure,contraction_zero _ x.property,tmul_zero]

theorem delta_square (n : ℕ) (x : V R I M (n+2)) : P.delta n (P.delta (n+1) x) = 0 := by
  apply forget_injective n
  rw [forget_delta,forget_delta,d_square,map_zero]

end Family
end
end Commuting.Excess
