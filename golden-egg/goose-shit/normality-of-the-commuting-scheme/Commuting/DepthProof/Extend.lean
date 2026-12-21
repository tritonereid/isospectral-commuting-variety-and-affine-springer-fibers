import Commuting.DepthProof.Line

/-! Splitting the polynomial Koszul terms and computing their matrices. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra MvPolynomial
noncomputable section
universe u
variable {R I M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

def extend {p q : ℕ} (f : (⋀[R]^p N) →ₗ[R] (⋀[R]^q M)) : V R I N p →ₗ[R] V R I M q :=
  TensorProduct.map LinearMap.id f

theorem extend_pure {p q : ℕ} (f : (⋀[R]^p N) →ₗ[R] (⋀[R]^q M))
    (g : Pol R I) (x : ⋀[R]^p N) : extend f (g ⊗ₜ[R] x) = g ⊗ₜ[R] f x := by
  rw [extend,TensorProduct.map_tmul]
  rfl

theorem extend_times {p q : ℕ} (f : (⋀[R]^p N) →ₗ[R] (⋀[R]^q M))
    (g : Pol R I) (x : V R I N p) :
    extend f (times p g x) = times q g (extend f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul h x => rw [times_pure,extend_pure,extend_pure,times_pure]

namespace Line
variable (D : Splitting R R N M)

def zero : V R I N 0 ≃ₗ[R] V R I M 0 :=
  LinearEquiv.ofLinear (extend (plain D 0)) (extend (tail D 0))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply,LinearMap.id_apply]
      induction x using TensorProduct.induction_on with
      | zero => rw [LinearMap.map_zero,LinearMap.map_zero]
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | tmul f x => rw [extend_pure,extend_pure,rebuild_zero])
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply,LinearMap.id_apply]
      induction x using TensorProduct.induction_on with
      | zero => rw [LinearMap.map_zero,LinearMap.map_zero]
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | tmul f x => rw [extend_pure,extend_pure,tail_plain])

theorem assemble (p : ℕ) (x : V R I M (p+1)) :
    extend (lead D p) (extend (head D p) x) +
      extend (plain D (p+1)) (extend (tail D (p+1)) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
  | tmul f x =>
    rw [extend_pure,extend_pure,extend_pure,extend_pure,← TensorProduct.tmul_add,rebuild_succ]

theorem read_head (p : ℕ) (x : V R I N p) (y : V R I N (p+1)) :
    extend (head D p) (extend (lead D p) x + extend (plain D (p+1)) y) = x := by
  rw [map_add]
  have hx : extend (head D p) (extend (lead D p) x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul f x => rw [extend_pure,extend_pure,head_lead]
  rw [hx,add_eq_left]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul f x => rw [extend_pure,extend_pure,head_plain,tmul_zero]

theorem read_tail (p : ℕ) (x : V R I N p) (y : V R I N (p+1)) :
    extend (tail D (p+1)) (extend (lead D p) x + extend (plain D (p+1)) y) = y := by
  rw [map_add]
  have hy : extend (tail D (p+1)) (extend (plain D (p+1)) y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul f x => rw [extend_pure,extend_pure,tail_plain]
  rw [hy,add_eq_right]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul f x => rw [extend_pure,extend_pure,tail_lead,tmul_zero]

def successor (p : ℕ) : (V R I N p × V R I N (p+1)) ≃ₗ[R] V R I M (p+1) :=
  LinearEquiv.ofLinear
    ((extend (lead D p)).coprod (extend (plain D (p+1))))
    ((extend (head D p)).prod (extend (tail D (p+1))))
    (LinearMap.ext (assemble D p))
    (LinearMap.ext fun x => Prod.ext (read_head D p x.1 x.2) (read_tail D p x.1 x.2))

theorem successor_apply (p : ℕ) (x : V R I N p) (y : V R I N (p+1)) :
    successor D p (x,y) = extend (lead D p) x + extend (plain D (p+1)) y := rfl

end Line
end
end Commuting.Excess
