import Commuting.GlobalDual.Thread

/-! Bounded above complexes of projectives lift through arbitrary
quasi-isomorphisms, with a chain homotopy witnessing the lift. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {A : Type u} [CommRing A] {X Y Z : Koszul.Complex A}
    (hp : ∀ i, Module.Projective A (X.X i))
    (hb : ∃ m : ℤ, ∀ i : ℤ, m ≤ i → Subsingleton (X.X i))
    (q : Y ⟶ Z) [QuasiIso q] (g : X ⟶ Z)
namespace Lifting

structure Stage (i : ℤ) where
  f : X.X i →ₗ[A] Y.X i
  s : ∀ j, X.X i →ₗ[A] Z.X j
  zero : ∀ j, j + 1 ≠ i → s j = 0
  chain : ∀ x, X.d i (i+1) x = 0 → Y.d i (i+1) (f x) = 0
  cycles : ∀ j, j + 1 = i → ∀ x, X.d i (i+1) x = 0 →
    q.f i (f x) = g.f i x + Z.d j i (s j x)

structure Link (i : ℤ) (D : Stage q g i) (E : Stage q g (i+1)) : Prop where
  chain : ∀ x, Y.d i (i+1) (D.f x) = E.f (X.d i (i+1) x)
  comm : ∀ x, q.f i (D.f x) =
    E.s i (X.d i (i+1) x) + Z.d (i-1) i (D.s (i-1) x) + g.f i x

include hp in
theorem predecessor (i : ℤ) (E : Stage q g (i+1)) : ∃ D : Stage q g i, Link q g i D E := by
  letI := hp i
  let a := E.f.comp (X.d i (i+1)).hom
  let b := (g.f i).hom + (E.s i).comp (X.d i (i+1)).hom
  have h (x : X.X i) : X.d (i+1) (i+1+1) (X.d i (i+1) x) = 0 :=
    ConcreteCategory.congr_hom (X.d_comp_d _ _ _) x
  have ha (x : X.X i) : Y.d (i+1) (i+1+1) (a x) = 0 := E.chain _ (h x)
  have hb (x : X.X i) : q.f (i+1) (a x) = Z.d i (i+1) (b x) := by
    change q.f (i+1) (E.f (X.d i (i+1) x)) =
      Z.d i (i+1) (g.f i x + E.s i (X.d i (i+1) x))
    rw [E.cycles i rfl _ (h x),map_add,show Z.d i (i+1) (g.f i x) =
      g.f (i+1) (X.d i (i+1) x) from ConcreteCategory.congr_hom (g.comm _ _) x]
  obtain ⟨f,s,he⟩ := lift_primitive q (show i-1+1 = i by omega) rfl rfl a ha b hb
  refine ⟨⟨f,component (W := Z.X) i s,vanishes s,?_,?_⟩,fun x => (he x).1,?_⟩
  · intro x hx
    change Y.d i (i+1) (f x) = 0
    rw [(he x).1]
    change E.f (X.d i (i+1) x) = 0
    rw [hx,map_zero]
  · intro j hj x hx
    obtain rfl : j = i-1 := by omega
    rw [at_prev,(he x).2]
    change g.f i x + E.s i (X.d i (i+1) x) + _ = _
    rw [hx,map_zero,add_zero]
  · intro x
    change q.f i (f x) = E.s i (X.d i (i+1) x) +
      Z.d (i-1) i (component (W := Z.X) i s (i-1) x) + g.f i x
    rw [at_prev,(he x).2]
    change g.f i x + E.s i (X.d i (i+1) x) + _ = _
    abel

omit [QuasiIso q] in
def empty (i : ℤ) (h : Subsingleton (X.X i)) : Stage q g i where
  f := 0
  s _ := 0
  zero _ _ := rfl
  chain _ _ := map_zero _
  cycles _ _ x _ := by rw [Subsingleton.elim x 0]; simp

omit [QuasiIso q] in
theorem empty_link (i : ℤ) (h : Subsingleton (X.X i)) (h' : Subsingleton (X.X (i+1))) :
    Link q g i (empty q g i h) (empty q g (i+1) h') := by
  constructor <;> intro x <;> rw [Subsingleton.elim x 0] <;> simp

end Lifting

include hp hb in
theorem lift_homotopy : ∃ f : X ⟶ Y, Nonempty (Homotopy (f ≫ q) g) := by
  obtain ⟨m,hm⟩ := hb
  obtain ⟨D,hD⟩ := Lifting.descend (Lifting.Link q g) m
    (fun i hi => Lifting.empty q g i (hm i hi)) (Lifting.predecessor hp q g)
    (fun i hi => Lifting.empty_link q g i (hm i hi) (hm (i+1) (by omega)))
  let f : X ⟶ Y := {
    f := fun i => ModuleCat.ofHom (D i).f
    comm' := by
      intro i j hij
      obtain rfl : i+1 = j := hij
      exact ModuleCat.hom_ext (LinearMap.ext (hD i).chain) }
  exact ⟨f,⟨Lifting.homotopy (fun i => (D i).s) (fun i => (D i).zero) (fun i => (hD i).comm)⟩⟩

end
end Commuting.GlobalDual
