import Commuting.Inner.Affine
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A nowhere-zero coefficient function on the intrinsic adjoint
group is constant. Polynomial one-parameter groups suffice. -/
namespace Commuting
noncomputable section
open Polynomial LieAlgebra

variable {k L : Type*} [Field k] [IsAlgClosed k]

theorem constant_path (p : k[X]) (h : ∀ a, p.eval a ≠ 0) : p.eval 1 = p.eval 0 := by
  have hd : p.degree = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hn
    exact h a ha
  rw [eq_C_of_degree_eq_zero hd,eval_C,eval_C]

namespace Inner
variable [CharZero k] [LieRing L] [LieAlgebra k L] {f : Aut k L → k}
    (hf : f ∈ regular k L) (hn : ∀ g ∈ generated k L, f g ≠ 0)

include hf hn

theorem unit_step (x : L) (hx : IsNilpotent (ad k L x)) {g : Aut k L} (hg : g ∈ generated k L) :
    f (step x hx * g) = f g := by
  obtain ⟨p,hp⟩ := polynomial x hx (translate_right hf g)
  have e := constant_path p (fun a => by
    rw [hp]
    exact hn _ ((generated k L).mul_mem (step_mem _ _) hg))
  simpa only [hp,path_one,path_zero,one_mul] using e

theorem unit_generated (g : Aut k L) (hg : g ∈ generated k L) : f g = f 1 := by
  induction hg using Subgroup.closure_induction_left with
  | one => rfl
  | mul_left a ha b hb ih =>
    obtain ⟨x,hx,rfl⟩ := ha
    exact (unit_step hf hn x hx hb).trans ih
  | inv_mul_cancel a ha b hb ih =>
    obtain ⟨x,hx,rfl⟩ := ha
    rw [step_inv]
    exact (unit_step hf hn _ _ hb).trans ih

omit hf hn in
theorem unit_group (p : functions (Ad k L)) (hp : ∀ g, p.val g ≠ 0) (g : adjoint k L) :
    p.val g = p.val 1 := by
  obtain ⟨f,hf,ef⟩ := extends_regular _ p
  have hn (a : Aut k L) (ha : a ∈ generated k L) : f a ≠ 0 :=
    (ef ⟨a,le_envelope _ ha⟩).symm ▸ hp _
  let z := f - algebraMap k (Aut k L → k) (f 1)
  have hz : z ∈ regular k L := Subalgebra.sub_mem _ hf (Subalgebra.algebraMap_mem _ _)
  have zero : ∀ a ∈ generated k L, z a = 0 := fun a ha =>
    sub_eq_zero.mpr (unit_generated hf hn a ha)
  rw [← ef,← ef]
  exact sub_eq_zero.mp (g.property z hz zero)
end Inner
end
end Commuting
