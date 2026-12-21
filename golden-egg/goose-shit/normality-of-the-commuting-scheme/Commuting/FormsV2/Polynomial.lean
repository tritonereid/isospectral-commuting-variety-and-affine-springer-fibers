import Commuting.FormsV2.Simplex

/-! Regular scalar and vector valued functions on the frame nerve.
Generators are the two ambient coordinates and matrix coefficients
of each frame and its inverse. -/
namespace Commuting.FormsV2
open Module LieAlgebra Inner
noncomputable section
universe u v w
variable {k L : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (C : Flag.Chamber H) (q : ℕ)

def poly : Subalgebra k (P C q → k) :=
  Algebra.adjoin k (Set.range (fun l : Dual k L => fun p : P C q => l p.x) ∪
    Set.range (fun l : Dual k L => fun p : P C q => l p.y) ∪
    Set.range (fun t : Fin (q+1) × Bool × L × Dual k L =>
      fun p : P C q => entry (Ad k L) t.2.1 t.2.2.1 t.2.2.2 (p.g t.1)))

variable {V : Type v} [AddCommGroup V] [Module k V] {U : Type w} [AddCommGroup U] [Module k U]

def Regular (f : P C q → V) : Prop := ∀ l : Dual k V, l ∘ f ∈ poly C q

variable {C q} {m : ℕ} {x y : P C q → V}

theorem poly_pull {a : P C q → k} (h : a ∈ poly C q) (f : Fin (q+1) → Fin (m+1)) :
    a ∘ P.pull f ∈ poly C m := by
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    apply Algebra.subset_adjoin
    rcases ha with ((⟨l,rfl⟩|⟨l,rfl⟩)|⟨⟨i,t⟩,rfl⟩)
    · exact .inl (.inl ⟨l,rfl⟩)
    · exact .inl (.inr ⟨l,rfl⟩)
    · exact .inr ⟨(f i,t),rfl⟩
  | algebraMap r => exact (poly C m).algebraMap_mem r
  | add _ _ _ _ ha hb => exact (poly C m).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (poly C m).mul_mem ha hb

namespace Regular

theorem pull (h : Regular C q x) (f : Fin (q+1) → Fin (m+1)) :
    Regular C m (x ∘ P.pull f) := fun l => poly_pull (h l) f

theorem const (v : V) : Regular C q (fun _ => v) := fun l => (poly C q).algebraMap_mem (l v)

theorem add (h : Regular C q x) (g : Regular C q y) : Regular C q (fun p => x p + y p) := by
  intro l
  simpa only [Function.comp_def,map_add,Pi.add_def] using (poly C q).add_mem (h l) (g l)

theorem smul (h : Regular C q x) {a : P C q → k} (ha : a ∈ poly C q) :
    Regular C q (fun p => a p • x p) := by
  intro l
  simpa only [Function.comp_def,map_smul,smul_eq_mul,Pi.mul_def] using (poly C q).mul_mem ha (h l)

theorem sum {I : Type*} {s : Finset I} {f : I → P C q → V} (h : ∀ i ∈ s, Regular C q (f i)) :
    Regular C q (fun p => ∑ i ∈ s, f i p) := by
  intro l
  rw [show l ∘ (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, l ∘ f i by
    funext p; rw [Function.comp_apply,map_sum,Finset.sum_apply]; rfl]
  exact (poly C q).sum_mem fun i hi => h i hi l

theorem linear (h : Regular C q x) (a : V →ₗ[k] U) :
    Regular C q (fun p => a (x p)) := fun l => h (l.comp a)

theorem incl (a : V →ₗ[k] U) (hi : Function.Injective a)
    (h : Regular C q (fun p => a (x p))) : Regular C q x := by
  intro l
  obtain ⟨l,rfl⟩ := LinearMap.dualMap_surjective_of_injective hi l
  exact h l

theorem app [FiniteDimensional k V] (h : Regular C q x) {a : P C q → V →ₗ[k] U}
    (ha : ∀ v, Regular C q (fun p => a p v)) :
    Regular C q (fun p => a p (x p)) := by
  let e := finBasis k V
  have eq : (fun p => a p (x p)) = fun p => ∑ i, e.coord i (x p) • a p (e i) := by
    funext p
    simpa only [map_sum,map_smul,Basis.coord_apply] using (congrArg (a p) (e.sum_repr (x p))).symm
  rw [eq]
  exact sum (fun i _ => (ha _).smul (h (e.coord i)))

end Regular

variable (C q)
theorem regular_x : Regular C q P.x := fun l => Algebra.subset_adjoin (.inl (.inl ⟨l,rfl⟩))
theorem regular_y : Regular C q P.y := fun l => Algebra.subset_adjoin (.inl (.inr ⟨l,rfl⟩))

variable (i j : Fin (q+1))
theorem regular_act (b : Bool) (z : L) :
    Regular C q (fun p => (Ad k L).act (signed b (p.g i)) z) :=
  fun l => Algebra.subset_adjoin (.inr ⟨(i,b,z,l),rfl⟩)

theorem regular_bx : Regular C q (fun p => p.bx i) :=
  Regular.incl C.up.subtype C.up.injective_subtype ((regular_x C q).app
    (a := fun p => ((Ad k L).act (p.g i)⁻¹).toLinearEquiv.toLinearMap) (regular_act C q i true))

theorem regular_by : Regular C q (fun p => p.by' i) :=
  Regular.incl C.up.subtype C.up.injective_subtype ((regular_y C q).app
    (a := fun p => ((Ad k L).act (p.g i)⁻¹).toLinearEquiv.toLinearMap) (regular_act C q i true))

theorem regular_move (z : L) :
    Regular C q (fun p => (Ad k L).act ((p.g i)⁻¹ * p.g j) z) := by
  simp_rw [Flag.Adjoint.mul]
  exact (regular_act C q j false z).app
    (a := fun p => ((Ad k L).act (p.g i)⁻¹).toLinearEquiv.toLinearMap) (regular_act C q i true)

theorem regular_borel (z : C.b) : Regular C q (fun p => p.borel i j z) :=
  Regular.incl C.up.subtype C.up.injective_subtype (regular_move C q i j z)

theorem regular_nil (z : C.pos) : Regular C q (fun p => p.nil i j z) :=
  Regular.incl C.pos.subtype C.pos.injective_subtype (regular_move C q i j z)

variable [IsAlgClosed k] [HasCentralRadical k L]
theorem regular_bracket : Regular C q (fun p => p.bracket i) :=
  Regular.incl C.pos.subtype C.pos.injective_subtype
    (((regular_by C q i).linear C.up.subtype).app
      (a := fun p => ad k L (p.bx i)) (fun z =>
        ((regular_bx C q i).linear C.up.subtype).linear ((ad k L).toLinearMap.flip z)))

end
end Commuting.FormsV2
