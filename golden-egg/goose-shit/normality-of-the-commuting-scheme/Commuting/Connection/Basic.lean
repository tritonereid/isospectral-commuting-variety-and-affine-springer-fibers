import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A connection along one field derivation. The trace of a derivative
against a commuting operator does not depend on the chosen connection. -/
namespace Commuting
open Module
noncomputable section

structure Connection {k K : Type*} [Field k] [Field K] [Algebra k K]
    (δ : Derivation k K K) (V : Type*) [AddCommGroup V] [Module K V] where
  op : V →+ V
  scalar : ∀ (a : K) (x : V), op (a • x) = δ a • x + a • op x

namespace Connection
variable {k K V : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
    [AddCommGroup V] [Module K V] (D E : Connection δ V)

def derivative (f : Module.End K V) : Module.End K V where
  toFun x := D.op (f x) - f (D.op x)
  map_add' := by intros; simp only [map_add]; abel
  map_smul' := by
    intro a x
    simp only [map_smul,D.scalar,map_add,RingHom.id_apply,smul_sub,add_sub_add_left_eq_sub]

theorem apply (f : Module.End K V) (x : V) :
    D.derivative f x = D.op (f x) - f (D.op x) := rfl

def difference : Module.End K V where
  toFun x := D.op x - E.op x
  map_add' := by intros; simp only [map_add]; abel
  map_smul' := by
    intro a x
    simp only [D.scalar,E.scalar,RingHom.id_apply,smul_sub,add_sub_add_left_eq_sub]

theorem inner (f : Module.End K V) :
    D.derivative f - E.derivative f = D.difference E * f - f * D.difference E := by
  ext x
  change D.op (f x) - f (D.op x) - (E.op (f x) - f (E.op x)) =
    (D.op (f x) - E.op (f x)) - f (D.op x - E.op x)
  rw [map_sub]
  abel

theorem independent (f g : Module.End K V) (h : Commute f g) :
    LinearMap.trace K V (g * D.derivative f) = LinearMap.trace K V (g * E.derivative f) := by
  rw [← sub_eq_zero,← map_sub,← mul_sub,inner,mul_sub,map_sub,
    LinearMap.trace_mul_cycle' K g (D.difference E) f,← mul_assoc,← mul_assoc,
    h.eq,sub_self]

def adjust (x : V) (l : Dual K V) : Connection δ V where
  op := D.op - (l.smulRight (D.op x)).toAddMonoidHom
  scalar := by
    intro r y
    change D.op (r • y) - l (r • y) • D.op x = δ r • y + r • (D.op y - l y • D.op x)
    rw [D.scalar,map_smul,smul_eq_mul,smul_sub,smul_smul,add_sub_assoc]

theorem adjusted {x : V} {l : Dual K V} (h : l x = 1) : (D.adjust x l).op x = 0 := by
  change D.op x - l x • D.op x = _
  rw [h,one_smul,sub_self]

def coordinate (δ : Derivation k K K) (ι : Type*) : Connection δ (ι → K) where
  op := {
    toFun := fun x i => δ (x i)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  scalar := by
    intro r x
    ext i
    change δ (r * x i) = δ r * x i + r * δ (x i)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (x i)]

end Connection
end
end Commuting
