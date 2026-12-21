import Commuting.Cup.Total
import Mathlib.LinearAlgebra.Isomorphisms

/-! Descent of a bilinear map in two variables along surjections. -/
namespace Commuting.Cup
noncomputable section
variable {R A B M N T : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup T] [Module R T]
    (f : A →ₗ[R] M) (hf : Function.Surjective f)
    (g : B →ₗ[R] N) (hg : Function.Surjective g)

def descend (u : A →ₗ[R] T) (h : ∀ a, f a = 0 → u a = 0) : M →ₗ[R] T :=
  ((LinearMap.ker f).liftQ u (fun a ha => h a ha)).comp
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap

theorem descend_apply (u : A →ₗ[R] T) (h : ∀ a, f a = 0 → u a = 0) (a : A) :
    descend f hf u h (f a) = u a := by
  let q := f.quotKerEquivOfSurjective hf
  change (LinearMap.ker f).liftQ u (fun z hz => h z hz) (q.symm (q ((LinearMap.ker f).mkQ a))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable (μ : A →ₗ[R] B →ₗ[R] T)
    (l : ∀ a, f a = 0 → ∀ b, μ a b = 0) (r : ∀ b, g b = 0 → ∀ a, μ a b = 0)

def descend₂ : M →ₗ[R] N →ₗ[R] T :=
  let m := descend f hf μ (fun a h => LinearMap.ext (l a h))
  (descend g hg m.flip (by
    intro b hb
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := hf x
    rw [LinearMap.flip_apply,LinearMap.zero_apply]
    dsimp only [m]
    rw [descend_apply]
    exact r b hb a)).flip

theorem descend₂_apply (a : A) (b : B) :
    descend₂ f hf g hg μ l r (f a) (g b) = μ a b := by
  rw [descend₂,LinearMap.flip_apply,descend_apply,LinearMap.flip_apply,descend_apply]

end
end Commuting.Cup
