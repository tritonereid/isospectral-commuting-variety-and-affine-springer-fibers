import Commuting.Parameter.Positive

/-! A homotopy retraction into the dual complex over the parameter ring.
The comparison maps include the signs of the chosen dual differential.
Only the nonpositive part and the homotopy through degree zero are used. -/
namespace Commuting.Ginzburg.Parameter
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {D : Type u} [CommRing D] (C : Koszul.Complex D)

structure Duality where
  toDual : ∀ n : ℕ, neg C n →ₗ[D] Module.Dual D (pos C n)
  fromDual : ∀ n : ℕ, Module.Dual D (pos C n) →ₗ[D] neg C n
  forward : ∀ n x, toDual n (down C n x) = (up C n).dualMap (toDual (n+1) x)
  backward : ∀ n y, fromDual n ((up C n).dualMap y) = down C n (fromDual (n+1) y)
  h : ∀ n : ℕ, neg C n →ₗ[D] neg C (n+1)
  h₁ : pos C 1 →ₗ[D] pos C 0
  atZero : ∀ x : pos C 0, fromDual 0 (toDual 0 x) =
    x + down C 0 (h 0 x) + h₁ (up C 0 x)
  atNeg : ∀ n x, fromDual (n+1) (toDual (n+1) x) =
    x + down C (n+1) (h (n+1) x) + h n (down C n x)

variable {C}

/-- Exactness of the positive complex gives exactness of its dual in
negative degrees. The extension of a functional uses an actual partial
inverse obtained by splitting the positive tail. -/
theorem Positive.dual_exact (H : Positive C) (n : ℕ) (f : Module.Dual D (pos C (n+1)))
    (hf : (up C n).dualMap f = 0) :
    ∃ g : Module.Dual D (pos C (n+2)), (up C (n+1)).dualMap g = f := by
  obtain ⟨s,hs⟩ := H.partial_inverse (n+1)
  refine ⟨f.comp s,LinearMap.ext fun x => ?_⟩
  have he : up C (n+1) (s (up C (n+1) x) - x) = 0 := by rw [map_sub,hs,sub_self]
  obtain ⟨y,hy⟩ := H.exact n _ he
  have h : f (up C n y) = 0 := DFunLike.congr_fun hf y
  rw [hy,map_sub,sub_eq_zero] at h
  exact h

namespace Duality
variable (δ : Duality C) (H : Positive C)

include δ H in
theorem negative (n : ℕ) (x : neg C (n+1)) (hx : down C n x = 0) :
    ∃ y, down C (n+1) y = x := by
  have hf : (up C n).dualMap (δ.toDual (n+1) x) = 0 := by rw [← δ.forward,hx,map_zero]
  obtain ⟨g,hg⟩ := H.dual_exact n _ hf
  refine ⟨δ.fromDual (n+2) g - δ.h (n+1) x,?_⟩
  rw [map_sub,← δ.backward,hg,δ.atNeg,hx,map_zero,add_zero,add_sub_cancel_right]

include δ H in
/-- Concentration is now obtained from vanishing in strictly positive
degrees together with a duality comparison. -/
theorem concentrated (i : ℤ) (hi : i ≠ 0) : Limits.IsZero (C.homology i) := by
  by_cases hp : 0 < i
  · exact H.vanish i hp
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -↑(n+1) := ⟨(-i-1).toNat,by omega⟩
  rw [← exactAt_iff_isZero_homology,exactAt_iff' C (-↑(n+2)) _ (minus n)
    (by simp; omega) (by simp [minus_eq]),ShortComplex.moduleCat_exact_iff]
  exact δ.negative H n

/-- The correction by an exact functional makes the degree-zero map
annihilate boundaries on the nose. -/
def normalized (s : pos C 1 →ₗ[D] pos C 0) : pos C 0 →ₗ[D] pos C 0 :=
  (δ.fromDual 0).comp ((LinearMap.id - (up C 0).dualMap.comp s.dualMap).comp (δ.toDual 0))

theorem normalized_apply (s : pos C 1 →ₗ[D] pos C 0) (x : pos C 0) :
    δ.normalized s x =
      δ.fromDual 0 (δ.toDual 0 x - (up C 0).dualMap (s.dualMap (δ.toDual 0 x))) := rfl

theorem normalized_boundary (s : pos C 1 →ₗ[D] pos C 0)
    (hs : ∀ x, up C 0 (s (up C 0 x)) = up C 0 x) (y : neg C 1) :
    δ.normalized s (down C 0 y) = 0 := by
  rw [normalized_apply,δ.forward]
  have e (f : Module.Dual D (pos C 1)) : (up C 0).dualMap f =
      (up C 0).dualMap (s.dualMap ((up C 0).dualMap f)) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.dualMap_apply,hs]
  rw [← e,sub_self,map_zero]

theorem normalized_cycle (s : pos C 1 →ₗ[D] pos C 0) (x : pos C 0)
    (hx : up C 0 x = 0) :
    ∃ y, δ.normalized s x = x + down C 0 y := by
  refine ⟨δ.h 0 x - δ.fromDual 1 (s.dualMap (δ.toDual 0 x)),?_⟩
  rw [normalized_apply,map_sub,δ.atZero,hx,map_zero,add_zero,δ.backward,map_sub,add_sub_assoc]

end Duality
end
end Commuting.Ginzburg.Parameter
