import Commuting.Koszul
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Defs

/-! Splitting the acyclic positive part of a complex of projective
modules over a Noether parameter ring. The argument only needs
boundedness and projectivity on the nonnegative side. -/
namespace Commuting.Ginzburg.Parameter
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {D : Type u} [CommRing D] (C : Koszul.Complex D)

abbrev pos (n : ℕ) := ↥(C.X (n : ℤ))
abbrev minus : ℕ → ℤ
  | 0 => ((0 : ℕ) : ℤ)
  | n+1 => -↑(n+1)
theorem minus_eq (n : ℕ) : minus n = -(n:ℤ) := by cases n <;> rfl

abbrev neg (n : ℕ) := ↥(C.X (minus n))
def up (n : ℕ) : pos C n →ₗ[D] pos C (n+1) := (C.d _ _).hom
def down (n : ℕ) : neg C (n+1) →ₗ[D] neg C n := (C.d _ _).hom

abbrev Z (n : ℕ) := LinearMap.ker (up C n)

theorem up_up (n : ℕ) (x : pos C n) : up C (n+1) (up C n x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d _ _ _) x

theorem down_up (x : neg C 1) : up C 0 (down C 0 x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d _ _ _) x

def toZ (n : ℕ) : pos C n →ₗ[D] Z C (n+1) :=
  (up C n).codRestrict _ (up_up C n)

structure Positive : Prop where
  bounded : ∃ N : ℕ, ∀ m ≥ N, Subsingleton (pos C m)
  projective : ∀ n, Module.Projective D (pos C n)
  vanish : ∀ i : ℤ, 0 < i → Limits.IsZero (C.homology i)

namespace Positive
variable {C} (H : Positive C)

include H in
theorem exact (n : ℕ) (x : pos C (n+1)) (hx : up C (n+1) x = 0) :
    ∃ y : pos C n, up C n y = x := by
  have h := (C.exactAt_iff_isZero_homology _).mpr (H.vanish (↑(n+1)) (by omega))
  rw [exactAt_iff' C (n:ℤ) _ (↑(n+2)) (by simp) (by simp; omega),
    ShortComplex.moduleCat_exact_iff] at h
  exact h x hx

include H in
theorem surj (n : ℕ) : Function.Surjective (toZ C n) := by
  intro z
  obtain ⟨y,hy⟩ := H.exact n z.val z.property
  exact ⟨y,Subtype.ext hy⟩

include H in
theorem lift (n : ℕ) [Module.Projective D (Z C (n+1))] :
    ∃ s : Z C (n+1) →ₗ[D] pos C n, ∀ z, up C n (s z) = z.val := by
  obtain ⟨s,hs⟩ := projective_lifting_property _ LinearMap.id (H.surj n)
  exact ⟨s,fun z => congrArg Subtype.val (DFunLike.congr_fun hs z)⟩

/-- A retraction onto the submodule of cycles. -/
def proj (n : ℕ) (s : Z C (n+1) →ₗ[D] pos C n)
    (hs : ∀ z, up C n (s z) = z.val) : pos C n →ₗ[D] Z C n :=
  (LinearMap.id - s.comp (toZ C n)).codRestrict _ (by
    intro x
    change up C n (x - s (toZ C n x)) = 0
    rw [map_sub,hs]
    exact sub_self _)

theorem proj_fixed (n : ℕ) (s : Z C (n+1) →ₗ[D] pos C n)
    (hs : ∀ z, up C n (s z) = z.val) (x : Z C n) :
    proj n s hs x.val = x := by
  apply Subtype.ext
  change x.val - s (toZ C n x.val) = x.val
  have he : toZ C n x.val = 0 := Subtype.ext x.property
  rw [he,map_zero,sub_zero]

include H in
theorem cycles_projective (n : ℕ) : Module.Projective D (Z C n) := by
  obtain ⟨N,hN⟩ := H.bounded
  suffices aux : ∀ m n : ℕ, N ≤ n + m → Module.Projective D (Z C n) from
    aux N n (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    haveI := hN i (by omega)
    exact Module.Projective.of_split (0 : Z C i →ₗ[D] D) 0 (Subsingleton.elim _ _)
  | succ m ih =>
    intro i hi
    letI := H.projective i
    letI := ih (i+1) (by omega)
    obtain ⟨s,hs⟩ := H.lift i
    exact Module.Projective.of_split (Z C i).subtype (proj i s hs)
      (LinearMap.ext (proj_fixed i s hs))

include H in
theorem retract (n : ℕ) : ∃ p : pos C n →ₗ[D] Z C n, ∀ z : Z C n, p z.val = z := by
  letI := H.cycles_projective (n+1)
  obtain ⟨s,hs⟩ := H.lift n
  exact ⟨proj n s hs,proj_fixed n s hs⟩

include H in
theorem partial_inverse (n : ℕ) :
    ∃ s : pos C (n+1) →ₗ[D] pos C n, ∀ x, up C n (s (up C n x)) = up C n x := by
  letI := H.cycles_projective (n+1)
  obtain ⟨f,hf⟩ := H.lift n
  obtain ⟨p,hp⟩ := H.retract (n+1)
  refine ⟨f.comp p,fun x => ?_⟩
  change up C n (f (p (toZ C n x).val)) = _
  rw [hp,hf]
  rfl

end Positive
end
end Commuting.Ginzburg.Parameter
