import Commuting.Connection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Passing to the quotient by a common eigenline using a complement. -/
namespace Commuting.Connection
open Module LinearMap
noncomputable section
variable {k K V : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
    [AddCommGroup V] [Module K V]

structure Line (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  x : V
  l : Dual K V
  pair : l x = 1

namespace Line
variable (b : Line K V)

abbrev W := LinearMap.ker b.l

def pr : V →ₗ[K] b.W :=
  (LinearMap.id - b.l.smulRight b.x).codRestrict b.W (by
    intro v
    change b.l (v - b.l v • b.x) = 0
    rw [map_sub,map_smul,b.pair,smul_eq_mul,mul_one,sub_self])

theorem pr_apply (v : V) : (b.pr v : V) = v - b.l v • b.x := rfl

@[simp] theorem pr_x : b.pr b.x = 0 := by
  apply Subtype.ext
  rw [pr_apply,b.pair,one_smul,sub_self]; rfl

@[simp] theorem pr_coe (x : b.W) : b.pr x = x := by
  apply Subtype.ext
  rw [pr_apply,show b.l x = 0 from x.property,zero_smul,sub_zero]

theorem drop [FiniteDimensional K V] : finrank K b.W < finrank K V := by
  apply Submodule.finrank_lt
  intro ht
  have h : b.x ∈ b.W := by rw [ht]; trivial
  exact one_ne_zero (b.pair.symm.trans h)

def lower (f : Module.End K V) : Module.End K b.W :=
  b.pr.comp (f.comp b.W.subtype)

theorem lower_apply (f : Module.End K V) (w : b.W) : b.lower f w = b.pr (f w) := rfl

theorem intertwine {f : Module.End K V} {a : K} (hf : f b.x = a • b.x) (v : V) :
    b.lower f (b.pr v) = b.pr (f v) := by
  rw [lower_apply,pr_apply,map_sub,map_smul,hf,map_sub,map_smul,map_smul,pr_x,smul_zero,
    smul_zero,sub_zero]

theorem lower_mul {f : Module.End K V} {a : K} (hf : f b.x = a • b.x)
    (g : Module.End K V) : b.lower (f*g) = b.lower f * b.lower g := by
  ext w
  rw [Module.End.mul_apply,lower_apply,lower_apply b g,intertwine _ hf,Module.End.mul_apply]

theorem power {f : Module.End K V} {a : K} (hf : f b.x = a • b.x) (n : ℕ) :
    (f^n) b.x = a^n • b.x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hf,smul_smul,pow_succ]

theorem lower_pow {f : Module.End K V} {a : K} (hf : f b.x = a • b.x) (n : ℕ) :
    b.lower (f^n) = b.lower f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    apply LinearMap.ext
    intro v
    rw [lower_apply,Module.End.one_apply,pr_coe,Module.End.one_apply]
  | succ n ih => rw [pow_succ',lower_mul _ hf,ih,pow_succ']

theorem trace_step [FiniteDimensional K V] {f : Module.End K V} {a : K}
    (hf : f b.x = a • b.x) :
    trace K V f = a + trace K b.W (b.lower f) := by
  have he : f = b.l.smulRight (f b.x) + (f.comp b.W.subtype).comp b.pr := by
    apply LinearMap.ext
    intro v
    change f v = b.l v • f b.x + f (b.pr v : V)
    rw [pr_apply,map_sub,map_smul,add_sub_cancel]
  conv_lhs => rw [he,map_add,trace_smulRight,hf,map_smul,b.pair,smul_eq_mul,mul_one,
    trace_comp_comm']
  rfl

variable (D : Connection δ V)

def induced : Connection δ b.W where
  op := b.pr.toAddMonoidHom.comp (D.op.comp b.W.subtype.toAddMonoidHom)
  scalar := by
    intro a w
    change b.pr (D.op (a • (w:V))) = δ a • w + a • b.pr (D.op w)
    rw [D.scalar,map_add,map_smul,map_smul,pr_coe]

theorem induced_pr (h : D.op b.x = 0) (v : V) :
    (b.induced D).op (b.pr v) = b.pr (D.op v) := by
  change b.pr (D.op (b.pr v : V)) = _
  rw [pr_apply,map_sub,D.scalar,h,smul_zero,add_zero,map_sub,map_smul,pr_x,smul_zero,sub_zero]

theorem lower_derivative (h : D.op b.x = 0) {f : Module.End K V} {a : K}
    (hf : f b.x = a • b.x) :
    b.lower (D.derivative f) = (b.induced D).derivative (b.lower f) := by
  apply LinearMap.ext
  intro w
  rw [lower_apply,apply,apply,map_sub,lower_apply,induced_pr _ _ h]
  exact congrArg (_ - ·) (b.intertwine hf (D.op w)).symm

theorem derivative_x (h : D.op b.x = 0) {f : Module.End K V} {a : K}
    (hf : f b.x = a • b.x) : D.derivative f b.x = δ a • b.x := by
  rw [apply,hf,D.scalar,h,smul_zero,add_zero,map_zero,sub_zero]

end Line
end
end Commuting.Connection
