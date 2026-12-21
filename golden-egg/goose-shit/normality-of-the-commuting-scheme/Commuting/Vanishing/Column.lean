import Commuting.Vanishing.Atlas

/-! A local coordinate description of a column determines both its
exterior representatives and its amplitude. Only the cochain groups
and their differentials enter the hypothesis. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (q : ℤ) (A : Atlas.{u})

structure Column where
  outside : ∀ i : ℤ, q < i → Subsingleton (K.X i)
  coord : ∀ (i : ℤ) (p : ℕ), q-i=p → K.X i ≃+ A.Raw p
  matrix : ∀ (i j : ℤ) (p : ℕ) (hi : i+1=j) (hp : q-j=p) x,
    coord j p hp (K.d i j x) = A.delta p (coord i (p+1) (by omega) x)

namespace Column
variable {K q A} (U : Column K q A)

theorem cycle {i : ℤ} {p : ℕ} (hp : q-i=p) (x : K.X i) :
    x ∈ Z K i ↔ A.Closed p (U.coord i p hp x) := by
  cases p with
  | zero =>
    letI := U.outside (i+1) (by omega)
    exact ⟨fun _ => trivial,fun _ => Subsingleton.elim _ _⟩
  | succ p =>
    have he : q-(i+1)=p := by omega
    change K.d i (i+1) x = 0 ↔ A.delta p (U.coord _ _ hp x) = 0
    rw [← U.matrix i (i+1) p rfl he]
    exact (map_eq_zero_iff _ (U.coord _ _ he).injective).symm

theorem boundary {i : ℤ} {p : ℕ} (hp : q-i=p) (x : K.X i) :
    x ∈ B K i ↔ ∃ y, A.delta p y = U.coord i p hp x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(U.matrix (i-1) i p (by omega) hp z).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := (U.coord (i-1) (p+1) (by omega)).surjective y
  exact ⟨z,(U.coord i p hp).injective ((U.matrix _ _ _ (by omega) hp z).trans hy)⟩

def representative (i : ℤ) (p : ℕ) (hp : q-i=p) (a : A.Tang p) : Z K i :=
  ⟨(U.coord i p hp).symm (A.includeAt p a),(U.cycle hp _).mpr
    (by rw [AddEquiv.apply_symm_apply]; exact A.closed _ _)⟩

theorem coordinate_rep (i : ℤ) (p : ℕ) (hp : q-i=p) (a : A.Tang p) :
    U.coord i p hp (U.representative i p hp a).val = A.includeAt p a :=
  (U.coord i p hp).apply_symm_apply _

theorem rep_zero (i : ℤ) (p : ℕ) (hp : q-i=p) : U.representative i p hp 0 = 0 := by
  apply Subtype.ext
  apply (U.coord i p hp).injective
  rw [U.coordinate_rep,map_zero,Submodule.coe_zero,map_zero]

theorem unique (i : ℤ) (p : ℕ) (hp : q-i=p) (x : Z K i) :
    ∃! a : A.Tang p, x.val - (U.representative i p hp a).val ∈ B K i := by
  simp only [U.boundary hp,map_sub,U.coordinate_rep]
  exact A.representative p _ ((U.cycle hp x.val).mp x.property)

include U in
theorem exact_outside (d : ℕ) (hr : A.Rank d) (i : ℤ)
    (h : q-i < 0 ∨ (d:ℤ) < q-i) : Limits.IsZero (K.homology i) := by
  rcases h with h|h
  · letI := U.outside i (by omega)
    apply (exact_iff _ _).mpr
    intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  let p := (q-i).toNat
  have hp : q-i=p := by omega
  letI := A.above_rank hr (show d < p by omega)
  apply (exact_iff _ _).mpr
  intro x hx
  obtain ⟨a,ha,_⟩ := U.unique i p hp ⟨x,hx⟩
  rw [Subsingleton.elim a 0,U.rep_zero,Submodule.coe_zero,sub_zero] at ha
  exact ha

end Column
end
end Commuting.Vanishing
