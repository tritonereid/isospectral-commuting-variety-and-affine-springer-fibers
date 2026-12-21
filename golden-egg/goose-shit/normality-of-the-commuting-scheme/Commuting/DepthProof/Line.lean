import Commuting.DepthProof.Equations
import Commuting.ExteriorLine

/-! Homogeneous pieces of the exterior algebra of R ⊕ N. The first
summand, with the distinguished generator on the left, is shifted. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra
noncomputable section
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

def induced (f : N →ₗ[R] M) (p : ℕ) : (⋀[R]^p N) →ₗ[R] (⋀[R]^p M) :=
  ((ExteriorAlgebra.map f).toLinearMap.comp (⋀[R]^p N).subtype).codRestrict _
    (fun x => map_degree f x.property)

def wedge (v : M) (p : ℕ) : (⋀[R]^p M) →ₗ[R] (⋀[R]^(p+1) M) :=
  ((LinearMap.mul R _ (ι R v)).comp (⋀[R]^p M).subtype).codRestrict _ fun x => by
    rw [exteriorPower,pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) x.property

namespace Line
variable (D : Splitting R R N M)

def tail (p : ℕ) := induced D.p p
def plain (p : ℕ) := induced D.s p

def head (p : ℕ) := (tail D p).comp (differential D.head p)
def lead (p : ℕ) := (wedge (D.a 1) p).comp (plain D p)

theorem project_lift (x : ExteriorAlgebra R N) : ExteriorAlgebra.map D.p (D.lift x) = x := by
  have h : (ExteriorAlgebra.map D.p).comp D.lift = AlgHom.id R _ := by
    ext n
    simp [Splitting.lift,D.section_p n]
  exact DFunLike.congr_fun h x

theorem project_u (x : ExteriorAlgebra R N) :
    ExteriorAlgebra.map D.p (D.u * D.lift x) = 0 := by
  rw [map_mul,Splitting.u,map_apply_ι]
  have h : D.p (D.a 1) = 0 := by
    change (D.e.symm (D.e (1,0))).2 = 0
    rw [D.e.symm_apply_apply]
  rw [h,map_zero,zero_mul]

theorem rebuild (x : ExteriorAlgebra R M) :
    D.u * D.lift (D.takeHead x) + D.lift (ExteriorAlgebra.map D.p x) = x := by
  obtain ⟨a,b,rfl⟩ := D.expand x
  rw [D.takeHead_sum,map_add,project_lift,project_u,add_zero,add_comm]

theorem rebuild_zero (x : ⋀[R]^0 M) : plain D 0 (tail D 0 x) = x := by
  have h := rebuild D x.val
  have he : D.takeHead x.val = 0 := by
    change ExteriorAlgebra.map D.p (contraction D.head x.val) = 0
    rw [contraction_zero D.head x.property,map_zero]
  rw [he,map_zero,mul_zero,zero_add] at h
  exact Subtype.ext h

theorem rebuild_succ (p : ℕ) (x : ⋀[R]^(p+1) M) :
    lead D p (head D p x) + plain D (p+1) (tail D (p+1) x) = x :=
  Subtype.ext (rebuild D x.val)

theorem tail_plain (p : ℕ) (x : ⋀[R]^p N) : tail D p (plain D p x) = x :=
  Subtype.ext (project_lift D x.val)

theorem tail_lead (p : ℕ) (x : ⋀[R]^p N) : tail D (p+1) (lead D p x) = 0 :=
  Subtype.ext (project_u D x.val)

theorem head_plain (p : ℕ) (x : ⋀[R]^(p+1) N) : head D p (plain D (p+1) x) = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.map D.p (contraction D.head (D.lift x.val)) = 0
  rw [D.contraction_lift,map_zero]

theorem head_lead (p : ℕ) (x : ⋀[R]^p N) : head D p (lead D p x) = x := by
  have h := D.takeHead_sum 0 x.val
  rw [map_zero,zero_add] at h
  exact Subtype.ext h

theorem d_plain (f : Dual R M) (p : ℕ) (x : ⋀[R]^(p+1) N) :
    differential f p (plain D (p+1) x) = plain D p (differential (f.comp D.s) p x) :=
  Subtype.ext (D.natural_section f x.val)

theorem d_lead (f : Dual R M) (p : ℕ) (x : ⋀[R]^(p+1) N) :
    differential f (p+1) (lead D (p+1) x) =
      f (D.a 1) • plain D (p+1) x - lead D p (differential (f.comp D.s) p x) := by
  apply Subtype.ext
  change contraction f (ι R (D.a 1) * D.lift x.val) = _
  rw [generator,Splitting.lift,D.natural_section]
  rfl

theorem d_lead_zero (f : Dual R M) (x : ⋀[R]^0 N) :
    differential f 0 (lead D 0 x) = f (D.a 1) • plain D 0 x := by
  apply Subtype.ext
  change contraction f (ι R (D.a 1) * D.lift x.val) = _
  rw [generator,Splitting.lift,D.natural_section,contraction_zero _ x.property,
    map_zero,mul_zero,sub_zero]
  rfl

end Line
end
end Commuting.Excess
