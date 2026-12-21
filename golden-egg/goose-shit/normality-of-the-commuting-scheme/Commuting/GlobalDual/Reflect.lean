import Commuting.GlobalDual.Lifting

/-! A lift through a quasi-isomorphism from a bounded above projective
complex is unique up to homotopy. The inductive step also produces a
higher homotopy for the comparison in the target. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Lifting
noncomputable section
universe u
variable {A : Type u} [CommRing A] {X Y Z : Koszul.Complex A}
    (hp : ∀ i, Module.Projective A (X.X i))
    (hb : ∃ m : ℤ, ∀ i : ℤ, m ≤ i → Subsingleton (X.X i))
    (q : Y ⟶ Z) [QuasiIso q] (f : X ⟶ Y) (h : Homotopy (f ≫ q) 0)
namespace Reflect

structure Stage (i : ℤ) where
  s : ∀ j, X.X i →ₗ[A] Y.X j
  r : ∀ j, X.X i →ₗ[A] Z.X j
  zero : ∀ j, j + 1 ≠ i → s j = 0
  chain : ∀ j, j + 1 = i → ∀ x, X.d i (i+1) x = 0 →
    Y.d j i (s j x) = f.f i x
  cycles : ∀ j, j + 1 = i → ∀ x, X.d i (i+1) x = 0 →
    q.f j (s j x) = h.hom i j x + Z.d (j-1) j (r (j-1) x)

def Link (i : ℤ) (D : Stage q f h i) (E : Stage q f h (i+1)) : Prop :=
  ∀ x, f.f i x = E.s i (X.d i (i+1) x) + Y.d (i-1) i (D.s (i-1) x) + (0 : Y.X i)

include hp in
theorem predecessor (i : ℤ) (E : Stage q f h (i+1)) :
    ∃ D : Stage q f h i, Link q f h i D E := by
  letI := hp i
  let a := (f.f i).hom - (E.s i).comp (X.d i (i+1)).hom
  let b := (h.hom i (i-1)).hom - (E.r (i-1)).comp (X.d i (i+1)).hom
  have hz (x : X.X i) : X.d (i+1) (i+1+1) (X.d i (i+1) x) = 0 :=
    ConcreteCategory.congr_hom (X.d_comp_d _ _ _) x
  have ha (x : X.X i) : Y.d i (i+1) (a x) = 0 := by
    change Y.d i (i+1) (f.f i x - E.s i (X.d i (i+1) x)) = 0
    rw [map_sub,E.chain i rfl _ (hz x),sub_eq_zero]
    exact ConcreteCategory.congr_hom (f.comm _ _) x
  have hh (x : X.X i) : q.f i (f.f i x) =
      h.hom (i+1) i (X.d i (i+1) x) + Z.d (i-1) i (h.hom i (i-1) x) := by
    have he := h.comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i by simp),zero_f_apply,add_zero] at he
    exact ConcreteCategory.congr_hom he x
  have hb (x : X.X i) : q.f i (a x) = Z.d (i-1) i (b x) := by
    change q.f i (f.f i x - E.s i (X.d i (i+1) x)) =
      Z.d (i-1) i (h.hom i (i-1) x - E.r (i-1) (X.d i (i+1) x))
    rw [map_sub,map_sub,hh,E.cycles i rfl _ (hz x)]
    abel
  obtain ⟨s,r,he⟩ := lift_primitive q (show i-1-1+1 = i-1 by omega)
    (show i-1+1 = i by omega) rfl a ha b hb
  refine ⟨⟨component (W := Y.X) i s,component (W := Z.X) (i-1) r,vanishes s,?_,?_⟩,?_⟩
  · intro j hj x hx
    obtain rfl : j = i-1 := by omega
    rw [at_prev,(he x).1]
    change f.f i x - E.s i (X.d i (i+1) x) = _
    rw [hx,map_zero,sub_zero]
  · intro j hj x hx
    obtain rfl : j = i-1 := by omega
    rw [at_prev,at_prev,(he x).2]
    change h.hom i (i-1) x - E.r (i-1) (X.d i (i+1) x) + _ = _
    rw [hx,map_zero,sub_zero]
  · intro x
    change f.f i x = E.s i (X.d i (i+1) x) +
      Y.d (i-1) i (component (W := Y.X) i s (i-1) x) + 0
    rw [at_prev,(he x).1]
    change f.f i x = _ + (f.f i x - E.s i (X.d i (i+1) x)) + 0
    abel

omit [QuasiIso q] in
def empty (i : ℤ) (hs : Subsingleton (X.X i)) : Stage q f h i where
  s _ := 0
  r _ := 0
  zero _ _ := rfl
  chain _ _ x _ := by rw [Subsingleton.elim x 0]; simp
  cycles _ _ x _ := by rw [Subsingleton.elim x 0]; simp

omit [QuasiIso q] in
theorem empty_link (i : ℤ) (hs : Subsingleton (X.X i)) (hs' : Subsingleton (X.X (i+1))) :
    Link q f h i (empty q f h i hs) (empty q f h (i+1) hs') := by
  intro x
  rw [Subsingleton.elim x 0]
  simp

include hp hb h in
theorem null : Nonempty (Homotopy f 0) := by
  obtain ⟨m,hm⟩ := hb
  obtain ⟨D,hD⟩ := Lifting.descend (Link q f h) m
    (fun i hi => empty q f h i (hm i hi)) (predecessor hp q f h)
    (fun i hi => empty_link q f h i (hm i hi) (hm (i+1) (by omega)))
  exact ⟨Lifting.homotopy (fun i => (D i).s) (fun i => (D i).zero) hD⟩

end Reflect

include hp hb in
theorem reflect_homotopy (f₁ f₂ : X ⟶ Y) (h : Homotopy (f₁ ≫ q) (f₂ ≫ q)) :
    Nonempty (Homotopy f₁ f₂) := by
  have he : Homotopy ((f₁ - f₂) ≫ q) 0 := by
    rw [Preadditive.sub_comp]
    exact Homotopy.equivSubZero h
  obtain ⟨u⟩ := Reflect.null hp hb q (f₁-f₂) he
  exact ⟨Homotopy.equivSubZero.symm u⟩

end
end Commuting.GlobalDual
