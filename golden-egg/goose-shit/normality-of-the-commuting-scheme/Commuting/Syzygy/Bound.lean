import Commuting.Syzygy.Before

/-! Inductive bounds on resolution terms. If the original cohomology
lives strictly between a and b, the left tail becomes projective after
d further steps, where d is the syzygy bound. -/
namespace Commuting.Syzygy
open CategoryTheory Module Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R)

structure Coherent where
  a : ℤ
  b : ℤ
  below : ∀ i, i ≤ a → Limits.IsZero (K.homology i)
  above : ∀ i, b ≤ i → Limits.IsZero (K.homology i)
  finite : ∀ i, Module.Finite R (K.homology i)

def Terminates (R : Type u) [CommRing R] (d : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    Through R M d → Module.Projective R M

variable {K} (H : Coherent K) (d : ℕ) {i : ℤ}

structure Good (S : Slot K i) : Prop where
  regular : ∀ n : ℕ, i + n ≤ H.a → Through R S.ker n
  trivial : i + d + 1 ≤ H.a → Subsingleton S.ker
  finished : i + d + 2 ≤ H.a → Subsingleton S.term

abbrev Done (i : ℤ) := {S : Slot K i // Good H d S}

def endSlot (i : ℤ) (hi : H.b ≤ i) : Done H d i := by
  let S : Slot K i := {
    term := ModuleCat.of R (Fin 0 → R)
    finite := inferInstanceAs (Module.Finite R (Fin 0 → R))
    proj := inferInstanceAs (Module.Projective R (Fin 0 → R))
    ker := ⊥
    map := 0
    cycles := fun _ _ => zero_mem _
    onto := fun y hy => ⟨0,zero_mem _,by
      rw [LinearMap.zero_apply,zero_sub]
      exact neg_mem ((exact_iff K i).mp (H.above i hi) hy)⟩ }
  letI : Subsingleton S.term := inferInstanceAs (Subsingleton (Fin 0 → R))
  refine ⟨S,fun n _ l _ _ => ?_,fun _ => inferInstance,fun _ => inferInstance⟩
  constructor
  intro j hj x y _
  haveI := (Submodule.mkQ_surjective (Ideal.ofList (l.take j) • (⊤ : Submodule R S.ker))).subsingleton
  exact Subsingleton.elim _ _

theorem endSlot_empty (i : ℤ) (hi : H.b ≤ i) :
    Subsingleton (endSlot H d i hi).val.term :=
  inferInstanceAs (Subsingleton (Fin 0 → R))

variable [IsNoetherianRing R] (ht : Terminates R d)

include ht in
theorem predecessor (T : Done H d (i+1)) :
    ∃ S : Done H d i, Nonempty (Link S.val T.val) := by
  have reg (S : Slot K i) (D : Link S T.val) :
      ∀ n : ℕ, i+n ≤ H.a → Through R S.ker n := by
    rintro (_|n) hn
    · exact zero
    exact D.through (H.below _ (by omega)) (T.property.regular n (by omega))
  by_cases hl : i + d + 1 ≤ H.a
  · haveI := ht T.val.ker (T.property.regular d (by omega))
    obtain ⟨U,⟨D⟩,hk,he⟩ := last T.val (H.below i (by omega)) (H.below (i+1) (by omega))
    exact ⟨⟨U,reg U D,fun _ => hk,fun h => he (T.property.trivial (by omega))⟩,⟨D⟩⟩
  haveI := H.finite i
  obtain ⟨U,⟨D⟩⟩ := extend T.val
  exact ⟨⟨U,reg U D,fun h => (hl h).elim,fun _ => False.elim (by omega)⟩,⟨D⟩⟩

end
end Commuting.Syzygy
