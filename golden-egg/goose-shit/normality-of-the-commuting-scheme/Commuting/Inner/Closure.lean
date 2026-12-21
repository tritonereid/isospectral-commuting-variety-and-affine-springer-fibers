import Commuting.Inner.Point

/-! Zariski closure inside Lie automorphisms. Translations and inversion
preserve the matrix coefficient algebra. All characters on a closed
subgroup are obtained by evaluation. -/
namespace Commuting.Inner
open Module Flag
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]

def universal (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] : Adjoint k L (Aut k L) where
  act := Aut.act
  mul := act_mul

abbrev regular (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] := functions (universal k L)

variable {f : Aut k L → k} (hf : f ∈ regular k L)

include hf in
theorem translate_left (a : Aut k L) : (fun g => f (a*g)) ∈ regular k L := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hz

    cases b
    · exact entry_mem (universal k L) false x (l.comp a.act.toLinearEquiv.toLinearMap)
    · simp only [entry,signed,if_true,mul_inv_rev,universal,act_mul]
      exact entry_mem (universal k L) true ((a⁻¹).act x) l
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ h h' => exact Subalgebra.add_mem _ h h'
  | mul _ _ _ _ h h' => exact Subalgebra.mul_mem _ h h'

include hf in
theorem translate_right (a : Aut k L) : (fun g => f (g*a)) ∈ regular k L := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hz

    cases b
    · exact entry_mem (universal k L) false (a.act x) l
    · simp only [entry,signed,if_true,mul_inv_rev,universal,act_mul]
      exact entry_mem (universal k L) true x (l.comp (a⁻¹).act.toLinearEquiv.toLinearMap)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ h h' => exact Subalgebra.add_mem _ h h'
  | mul _ _ _ _ h h' => exact Subalgebra.mul_mem _ h h'

include hf in
theorem inverted : (fun g => f g⁻¹) ∈ regular k L := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hz

    cases b
    · exact entry_mem _ true x l
    · simp only [entry,signed,if_true,inv_inv]
      exact entry_mem (universal k L) false x l
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ h h' => exact Subalgebra.add_mem _ h h'
  | mul _ _ _ _ h h' => exact Subalgebra.mul_mem _ h h'

variable (S : Subgroup (Aut k L))

def envelope : Subgroup (Aut k L) where
  carrier := {a | ∀ f ∈ regular k L, (∀ g ∈ S, f g = 0) → f a = 0}
  one_mem' _ _ h := h 1 S.one_mem
  mul_mem' {_ b} ha hb _ hf hz :=
    ha _ (translate_right hf b) fun g hg =>
      hb _ (translate_left hf g) fun _ hr => hz _ (S.mul_mem hg hr)
  inv_mem' {_} ha _ hf hz := ha _ (inverted hf) fun _ hg => hz _ (S.inv_mem hg)

theorem le_envelope : S ≤ envelope S := fun _ ha _ _ h => h _ ha

include hf in
theorem restrict_mem : (fun g : S => f g.val) ∈ functions (action S) := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hz
    cases b
    · exact entry_mem (action S) false x l
    · exact entry_mem (action S) true x l
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ h h' => exact Subalgebra.add_mem _ h h'
  | mul _ _ _ _ h h' => exact Subalgebra.mul_mem _ h h'

theorem extends_regular (p : functions (action S)) :
    ∃ f ∈ regular k L, ∀ g : S, f g.val = p.val g := by
  obtain ⟨p,hp⟩ := p
  change ∃ f ∈ regular k L, ∀ g : S, f g.val = p g
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hz
    exact ⟨_,entry_mem (universal k L) b x l,fun g => by cases b <;> rfl⟩
  | algebraMap c => exact ⟨_,Subalgebra.algebraMap_mem (regular k L) c,fun _ => rfl⟩
  | add _ _ _ _ h h' =>
    obtain ⟨u,hu,eu⟩ := h
    obtain ⟨v,hv,ev⟩ := h'
    exact ⟨_,Subalgebra.add_mem _ hu hv,fun g => by rw [Pi.add_apply,eu,ev]; rfl⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨u,hu,eu⟩ := h
    obtain ⟨v,hv,ev⟩ := h'
    exact ⟨_,Subalgebra.mul_mem _ hu hv,fun g => by rw [Pi.mul_apply,eu,ev]; rfl⟩

def restrict (f : regular k L) : functions (action S) := ⟨_, restrict_mem f.property S⟩

variable (e : Basis ι k L) (j : functions (action S) →ₐ[k] k)

theorem eval_at (f : regular k L) : f.val (point e (action S) j) = j (restrict S f) := by
  obtain ⟨f,hf⟩ := f
  change f (point e (action S) j) = j ⟨_,restrict_mem hf S⟩
  induction hf using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨⟨b,x,l⟩,rfl⟩ := hr
    change l ((signed b (point e (action S) j)).act x) = _
    rw [point_apply,matrix_eval]
    cases b <;> rfl
  | algebraMap c => exact (j.commutes c).symm
  | add p q hp hq ep eq =>
    rw [Pi.add_apply,ep,eq,← map_add]
    rfl
  | mul p q hp hq ep eq =>
    rw [Pi.mul_apply,ep,eq,← map_mul]
    rfl

include e in
theorem full (j : functions (action (envelope S)) →ₐ[k] k) :
    ∃ g : envelope S, ∀ p, j p = p.val g := by
  let a := point e (action (envelope S)) j
  have ha : a ∈ envelope S := by
    intro f hf hz
    have he : restrict (envelope S) ⟨f,hf⟩ = 0 :=
      Subtype.ext (funext fun g => g.property f hf hz)
    exact (eval_at (envelope S) e j ⟨f,hf⟩).trans (by rw [he,map_zero])
  refine ⟨⟨a,ha⟩,fun p => ?_⟩
  obtain ⟨f,hf,he⟩ := extends_regular _ p
  have hr : restrict (envelope S) ⟨f,hf⟩ = p := Subtype.ext (funext he)
  exact (congrArg j hr.symm).trans ((eval_at _ e j ⟨f,hf⟩).symm.trans (he ⟨a,ha⟩))
end
end Commuting.Inner
