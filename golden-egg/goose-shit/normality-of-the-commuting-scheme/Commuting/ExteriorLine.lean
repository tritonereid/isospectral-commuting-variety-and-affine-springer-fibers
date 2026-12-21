import Commuting.FlagDifferential

namespace Commuting.Exterior
open ExteriorAlgebra DirectSum
noncomputable section
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def parity : ExteriorAlgebra R N →ₐ[R] ExteriorAlgebra R N :=
  ExteriorAlgebra.map (-LinearMap.id : N →ₗ[R] N)

theorem parity_twice (x : ExteriorAlgebra R N) : parity (parity x) = x := by
  have he : (parity (R := R) (N := N)).comp parity = AlgHom.id R _ := by
    ext n
    simp [parity]
  exact DFunLike.congr_fun he x

namespace Splitting
variable (D : Splitting R R N M)

def u : ExteriorAlgebra R M := ι R (D.a 1)

def head : Module.Dual R M := (LinearMap.fst _ _ _).comp D.e.symm.toLinearMap

def lift : ExteriorAlgebra R N →ₐ[R] ExteriorAlgebra R M := ExteriorAlgebra.map D.s

def takeHead : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N :=
  (ExteriorAlgebra.map D.p).toLinearMap.comp (contraction D.head)

theorem head_a (r : R) : D.head (D.a r) = r := by
  change (D.e.symm (D.e (r,0))).1 = r
  rw [D.e.symm_apply_apply]

theorem head_s (n : N) : D.head (D.s n) = 0 := by
  change (D.e.symm (D.e (0,n))).1 = 0
  rw [D.e.symm_apply_apply]

theorem square_zero : D.u * D.u = 0 := ι_sq_zero _

theorem commute_u (x : ExteriorAlgebra R N) : D.lift x * D.u = D.u * D.lift (parity x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes,Algebra.commutes]
  | ι n =>
    rw [lift,parity,map_apply_ι,map_apply_ι,LinearMap.neg_apply,LinearMap.id_apply,
      map_neg,map_neg,map_apply_ι,mul_neg]
    exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  | add x y hx hy => rw [map_add,add_mul,map_add,map_add,mul_add,hx,hy]
  | mul x y hx hy => rw [map_mul,mul_assoc,hy,← mul_assoc,hx,map_mul,map_mul,mul_assoc]

theorem multiply (a b c d : ExteriorAlgebra R N) :
    (D.lift a + D.u * D.lift b) * (D.lift c + D.u * D.lift d) =
    D.lift (a*c) + D.u * D.lift (parity a * d + b*c) := by
  have eu (x : ExteriorAlgebra R N) : D.u * D.lift x * D.u = 0 := by
    rw [mul_assoc,D.commute_u,← mul_assoc,D.square_zero,zero_mul]
  rw [add_mul,mul_add,mul_add,← mul_assoc (D.lift a) D.u,D.commute_u,
    ← mul_assoc (D.u * D.lift b) D.u,eu,zero_mul,add_zero,
    map_mul,map_add,map_mul,map_mul,mul_add,← mul_assoc D.u,← mul_assoc D.u,add_assoc]

theorem expand (z : ExteriorAlgebra R M) :
    ∃ a b, z = D.lift a + D.u * D.lift b := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap R _ r,0,by rw [map_zero,mul_zero,add_zero,AlgHom.commutes]⟩
  | ι m =>
    let n := D.p m
    let r := D.head m
    have he : m = D.s n + r • D.a 1 := by
      rw [← D.a.map_smul,smul_eq_mul,mul_one]
      change m = D.e (0,n) + D.e (r,0)
      rw [← D.e.map_add,Prod.mk_add_mk,zero_add,add_zero]
      exact (D.e.apply_symm_apply m).symm
    refine ⟨ι R n,algebraMap R _ r,?_⟩
    conv_lhs => rw [he,map_add,map_smul]
    rw [lift,map_apply_ι,AlgHom.commutes,← Algebra.commutes,← Algebra.smul_def]
    rfl
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [map_add,map_add,mul_add,add_add_add_comm]⟩
  | mul x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨_,_,D.multiply a b c d⟩

theorem contraction_lift (z : ExteriorAlgebra R N) : contraction D.head (D.lift z) = 0 := by
  have h : D.head.comp D.s = 0 := LinearMap.ext D.head_s
  rw [lift,D.natural_section,h]
  simp [contraction]

theorem takeHead_sum (a b : ExteriorAlgebra R N) :
    D.takeHead (D.lift a + D.u * D.lift b) = b := by
  change ExteriorAlgebra.map D.p (contraction D.head _) = _
  rw [map_add,D.contraction_lift,zero_add,u,generator,D.head_a,one_smul,
    D.contraction_lift,mul_zero,sub_zero]
  have he : (ExteriorAlgebra.map D.p).comp D.lift = AlgHom.id R _ := by
    ext n
    simp [lift,D.section_p n]
  exact DFunLike.congr_fun he b

theorem takeHead_mul (a b c d : ExteriorAlgebra R N) :
    D.takeHead ((D.lift a + D.u * D.lift b) * (D.lift c + D.u * D.lift d)) =
      parity a * d + b*c := by rw [D.multiply,D.takeHead_sum]

end Splitting
end
end Commuting.Exterior
