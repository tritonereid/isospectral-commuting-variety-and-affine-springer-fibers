import Commuting.Inner.Group

/-! Coordinate functions on an arbitrary group of Lie automorphisms.
Both the action matrix and its inverse are included. -/
namespace Commuting.Inner
open Module Flag
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]

def signed (i : Bool) (g : G) := if i then g⁻¹ else g

theorem signed_inv (i : Bool) (g : G) : signed (!i) g = (signed i g)⁻¹ := by
  cases i <;> simp [signed]

variable (A : Adjoint k L G)

def entry (i : Bool) (x : L) (l : Dual k L) (g : G) := l (A.act (signed i g) x)

def functions : Subalgebra k (G → k) :=
  Algebra.adjoin k (Set.range fun t : Bool × L × Dual k L => entry A t.1 t.2.1 t.2.2)

theorem entry_mem (i : Bool) (x : L) (l : Dual k L) : entry A i x l ∈ functions A :=
  Algebra.subset_adjoin ⟨(i,x,l),rfl⟩

def coeff (i : Bool) (x : L) (l : Dual k L) : functions A := ⟨_,entry_mem A i x l⟩

theorem coeff_apply (i : Bool) (x : L) (l : Dual k L) (g : G) :
    (coeff A i x l).val g = l (A.act (signed i g) x) := rfl

theorem functions_ind {P : (G → k) → Prop}
    (gen : ∀ i x l, P (entry A i x l)) (const : ∀ c : k, P (fun _ => c))
    (add : ∀ f g, P f → P g → P (f+g)) (mul : ∀ f g, P f → P g → P (f*g))
    {f : G → k} (hf : f ∈ functions A) : P f := by
  induction hf using Algebra.adjoin_induction with
  | mem r hr => obtain ⟨⟨i,x,l⟩,rfl⟩ := hr; exact gen i x l
  | algebraMap c => exact const c
  | add _ _ _ _ hp hq => exact add _ _ hp hq
  | mul _ _ _ _ hp hq => exact mul _ _ hp hq

variable {ι : Type*} [Fintype ι] (e : Basis ι k L)

theorem dual_expansion (l : Dual k L) (x : L) :
    ∑ i, (e.coord i) x * l (e i) = l x := by
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using congrArg l (e.sum_repr x)

theorem entry_expansion (b : Bool) (x : L) (l : Dual k L) :
    entry A b x l = ∑ i, ∑ j, (e.coord i x * l (e j)) • entry A b (e i) (e.coord j) := by
  ext g
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry]
  let h := A.act (signed b g)
  have he (i : ι) : ∑ j, e.coord i x * l (e j) * e.coord j (h (e i)) =
      e.coord i x * l (h (e i)) := by
    rw [← dual_expansion e l (h (e i)),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change l (h x) = ∑ i, ∑ j, e.coord i x * l (e j) * e.coord j (h (e i))
  simp_rw [he]
  exact (dual_expansion e (l.comp h.toLinearEquiv.toLinearMap) x).symm

include e in
theorem finite : Algebra.FiniteType k (functions A) := by
  rw [← Subalgebra.fg_iff_finiteType,Subalgebra.fg_def]
  let s := Set.range fun t : Bool × ι × ι => entry A t.1 (e t.2.1) (e.coord t.2.2)
  refine ⟨s,Set.finite_range _,le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro _ ⟨⟨b,i,j⟩,rfl⟩
    exact entry_mem A _ _ _
  · rintro _ ⟨⟨b,x,l⟩,rfl⟩
    change entry A b x l ∈ Algebra.adjoin k s
    rw [entry_expansion A e]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
      (Algebra.adjoin k s).smul_mem (Algebra.subset_adjoin (show entry A b (e i) (e.coord j) ∈ s from ⟨(b,i,j),rfl⟩)) _

end
end Commuting.Inner
