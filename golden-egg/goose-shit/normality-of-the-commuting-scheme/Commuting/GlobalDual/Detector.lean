import Commuting.GlobalDual.Dual

/-! A functional on the derived fibre of a complex of projectives.
It vanishes on incoming boundaries but is defined on the entire term. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A B k M : Type u} [CommRing A] [CommRing B] [CommRing k]
    [AddCommGroup M] [Module A M]
    {φ : A →+* k} {Y : Koszul.Complex A} {n d : ℕ}

/-- Lifting a functional along a quotient of coefficient rings.
No projectivity assumption on the kernel of the quotient is needed. -/
theorem lift_semilinear [Module.Projective A M] (μ : M →ₛₗ[φ] k)
    (ψ : A →+* B) (π : B →+* k) (h : ∀ r, π (ψ r) = φ r) (sur : Function.Surjective π) :
    ∃ ν : M →ₛₗ[ψ] B, ∀ z, π (ν z) = μ z := by
  letI : Algebra A k := φ.toAlgebra
  letI : Algebra A B := ψ.toAlgebra
  let f : B →ₗ[A] k := {
    toFun := π
    map_add' := map_add _
    map_smul' := fun a x => by
      change π (ψ a * x) = φ a * π x
      rw [map_mul,h] }
  let g : M →ₗ[A] k := {
    toFun := μ
    map_add' := map_add _
    map_smul' := fun a x => μ.map_smulₛₗ a x }
  obtain ⟨s,hs⟩ := projective_lifting_property f g sur
  exact ⟨{ toFun := s, map_add' := map_add _, map_smul' := fun a x => s.map_smul a x },
    fun x => DFunLike.congr_fun hs x⟩

structure Detector (φ : A →+* k) (Y : Koszul.Complex A) (n : ℕ) where
  eval : low Y n →ₛₗ[φ] k
  kills : ∀ y : low Y (n+1), eval (δ Y n y) = 0

def Closed (φ : A →+* k) (Y : Koszul.Complex A) (d : ℕ) (v : low Y d) : Prop :=
  ∀ f : Dual A (Y.X (index d (-1))), φ (f (Y.d (-(d:ℤ)) (index d (-1)) v)) = 0

namespace Detector
variable (μ : Detector φ Y d)

/-- Correct the chosen lift to an actual cocycle in the dual complex.
The correction is invisible on the fibre by reflexivity of the
term in degree -d-1 and vanishing of μ on boundaries. -/
theorem correct (hs : Function.Surjective φ) (h : Perfect Y) (p : Positive (dual Y d)) :
    ∃ f : Dual A (low Y d), (δ Y d).dualMap f = 0 ∧ ∀ v, φ (f v) = μ.eval v := by
  letI := h.projective (-(d:ℤ))
  letI := h.projective (-↑(d+1))
  letI := h.finite (-↑(d+1))
  obtain ⟨ν,hν⟩ := lift_semilinear μ.eval (RingHom.id A) φ (fun _ => rfl) hs
  obtain ⟨s,he⟩ := p.partial_inverse 0
  let g : Dual A (low Y (d+1)) := (δ Y d).dualMap ν
  let t : Dual A (low Y (d+1)) →ₗ[A] Dual A (low Y d) := s
  refine ⟨ν - t g,?_,?_⟩
  · rw [map_sub,sub_eq_zero]
    exact (he ν).symm
  · intro v
    obtain ⟨y,hy⟩ := (evalEquiv A (low Y (d+1))).surjective ((Module.Dual.eval A _ v).comp t)
    have hz : g y = t g v := DFunLike.congr_fun hy g
    rw [LinearMap.sub_apply,map_sub,← hz]
    change φ (ν v) - φ (ν (δ Y d y)) = μ.eval v
    rw [hν,hν,μ.kills,sub_zero]

/-- Perfect duality and absence of positive cohomology turn a
nonzero value on one derived fibre into a global cohomology class. -/
theorem represents (hs : Function.Surjective φ) (h : Perfect Y)
    (P : Y ⟶ dual Y d) [QuasiIso P]
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i)) :
    ∃ x : Z Y 0, ∀ v : low Y d, Closed φ Y d v → φ (bilinear P x.val v) = μ.eval v := by
  obtain ⟨f,hf,e⟩ := μ.correct hs h (dual_positive P h van)
  obtain ⟨x,hx,b,hb⟩ := cycle_surj P f hf
  refine ⟨⟨x,hx⟩,fun v hv => ?_⟩
  have heq : bilinear P x v - f v =
      (show Dual A (Y.X (index d (-1))) from b) (Y.d (-(d:ℤ)) (index d (-1)) v) :=
    DFunLike.congr_fun (show bilinear P x - f = (Y.d _ _).hom.dualMap
      (show Dual A (Y.X (index d (-1))) from b) from hb) v
  rw [← e,← sub_eq_zero,← map_sub,heq]
  exact hv _

end Detector
end
end Commuting.GlobalDual
