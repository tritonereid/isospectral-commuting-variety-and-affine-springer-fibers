import Commuting.Cech.Three
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The two-chart Čech total complex for a Koszul differential that is
locally a single non-zero-divisor.  The two copies of A describe the
charts, T the intersection and d the local equation in either frame. -/
namespace Commuting.Cech
open CategoryTheory
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T]

structure Cover (k A T : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T] where
  u : A →ₐ[k] T
  v : A →ₐ[k] T
  d : A
  c : Tˣ
  transition : v d = (c : T) * u d
  neq : d ≠ 0
  neq' : u d ≠ 0
  split : ∀ z : T, ∃ p q : A, u p - v q = z

namespace Cover
variable (P : Cover k A T)

/-- Degrees -1 → 0. The third component is the Čech differential
in the first local frame of the line bundle. -/
def first : A × A →ₗ[k] (A × A) × T where
  toFun p := ((P.d*p.1,P.d*p.2),P.u p.1 - (P.c : T) * P.v p.2)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add,Prod.mk_add_mk]
    congr 1
    abel
  map_smul' a p := by
    simp [smul_sub]

/-- Degrees 0 → 1, with the totalization sign. -/
def last : (A × A) × T →ₗ[k] T where
  toFun p := P.u p.1.1 - P.v p.1.2 - P.u P.d * p.2
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add]; abel
  map_smul' a p := by simp [smul_sub]

theorem square : P.last.comp P.first = 0 := by
  apply LinearMap.ext
  intro p
  change P.u (P.d*p.1) - P.v (P.d*p.2) - P.u P.d * (P.u p.1 - (P.c:T) * P.v p.2) = 0
  rw [map_mul,map_mul,P.transition]
  ring

def total : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.moduleCatMk P.first P.last P.square

def complex := Three.complex P.total

theorem negative [IsDomain A] : Function.Injective P.first := by
  intro x y h
  exact Prod.ext (mul_left_cancel₀ P.neq (congrArg (fun p => p.1.1) h))
    (mul_left_cancel₀ P.neq (congrArg (fun p => p.1.2) h))

theorem positive : Function.Surjective P.last := by
  intro z
  obtain ⟨p,q,h⟩ := P.split z
  exact ⟨((p,q),0),by change P.u p - P.v q - P.u P.d * 0 = z; rw [mul_zero,sub_zero,h]⟩

theorem vanish [IsDomain A] (i : ℤ) (hi : i ≠ 0) : Limits.IsZero (P.complex.homology i) :=
  Three.vanish P.total P.negative P.positive i hi

/-- After forgetting the homotopy component, a zero-cycle is a pair
of polynomials which agree modulo the equation on the overlap. -/
def cycles : Subalgebra k (A × A) where
  carrier := {p | P.u P.d ∣ P.u p.1 - P.v p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_setOf_eq,Prod.fst_add,Prod.snd_add,map_add]
    rw [add_sub_add_comm]
    exact dvd_add hp hq
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_setOf_eq,Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [show P.u p.1 * P.u q.1 - P.v p.2 * P.v q.2 =
      (P.u p.1 - P.v p.2) * P.u q.1 + P.v p.2 * (P.u q.1 - P.v q.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hq _)
  algebraMap_mem' r := by
    change P.u P.d ∣ P.u (algebraMap k A r) - P.v (algebraMap k A r)
    rw [P.u.commutes,P.v.commutes,sub_self]
    exact dvd_zero _

/-- Degree-zero multiplication is componentwise on the two frame sections. -/
def boundaries : Ideal P.cycles where
  carrier := {z | P.d ∣ z.val.1 ∧ P.d ∣ z.val.2}
  zero_mem' := ⟨dvd_zero _,dvd_zero _⟩
  add_mem' hp hq := ⟨dvd_add hp.1 hq.1,dvd_add hp.2 hq.2⟩
  smul_mem' a _ hp := ⟨dvd_mul_of_dvd_right hp.1 a.val.1,dvd_mul_of_dvd_right hp.2 a.val.2⟩

abbrev HZero := ↥P.cycles ⧸ P.boundaries

end Cover
end
end Commuting.Cech
