import Commuting.GlobalDual.Step

/-! Descending induction for lifting maps and homotopies into a
complex indexed by all integers. -/
namespace Commuting.GlobalDual.Lifting
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u

section
variable {B : ℤ → Type*} (link : ∀ i, B i → B (i+1) → Prop)
    (m : ℤ) (top : ∀ i, m ≤ i → B i)
    (step : ∀ i (u : B (i+1)), ∃ t : B i, link i t u)

def seq (i : ℤ) : B i :=
  if h : m ≤ i then top i h else (step i (seq (i+1))).choose
termination_by (m-i).toNat
decreasing_by omega

theorem seq_eq (i : ℤ) (hi : m ≤ i) : seq link m top step i = top i hi := by
  rw [seq,dif_pos hi]

include step in
theorem descend (h : ∀ i (hi : m ≤ i), link i (top i hi) (top (i+1) (by omega))) :
    ∃ f : ∀ i, B i, ∀ i, link i (f i) (f (i+1)) := by
  refine ⟨seq link m top step,fun i => ?_⟩
  by_cases hi : m ≤ i
  · rw [seq_eq link m top step i hi,seq_eq link m top step (i+1) (by omega)]
    exact h i hi
  · rw [seq,dif_neg hi]
    exact (step _ _).choose_spec
end

variable {A : Type u} [CommRing A] {X Y Z : Koszul.Complex A} {i : ℤ}

def component (i : ℤ) {V : Type u} [AddCommGroup V] [Module A V] {W : ℤ → ModuleCat.{u} A}
    (s : V →ₗ[A] W (i-1)) (j : ℤ) : V →ₗ[A] W j :=
  if h : i-1 = j then h ▸ s else 0

theorem at_prev {V : Type u} [AddCommGroup V] [Module A V] {W : ℤ → ModuleCat.{u} A}
    (s : V →ₗ[A] W (i-1)) : component (W := W) i s (i-1) = s := by
  rw [component,dif_pos rfl]

theorem vanishes {V : Type u} [AddCommGroup V] [Module A V] {W : ℤ → ModuleCat.{u} A}
    (s : V →ₗ[A] W (i-1)) (j : ℤ) (h : j + 1 ≠ i) :
    component (W := W) i s j = 0 := by
  rw [component,dif_neg (show i-1 ≠ j by omega)]

def homotopy {f g : X ⟶ Y} (s : ∀ i j, X.X i →ₗ[A] Y.X j)
    (zero : ∀ i j, j + 1 ≠ i → s i j = 0)
    (comm : ∀ i x, f.f i x = s (i+1) i (X.d i (i+1) x) + Y.d (i-1) i (s i (i-1) x) +
      g.f i x) : Homotopy f g where
  hom i j := ModuleCat.ofHom (s i j)
  zero i j h := ModuleCat.hom_ext (zero i j h)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i by simp)]
    exact ModuleCat.hom_ext (LinearMap.ext (comm i))

end
end Commuting.GlobalDual.Lifting
