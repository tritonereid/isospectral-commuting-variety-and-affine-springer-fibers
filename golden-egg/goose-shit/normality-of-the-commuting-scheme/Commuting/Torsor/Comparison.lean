import Commuting.Torsor.Splitting

/-! Every equivariant morphism between two torsors is an isomorphism.
We prove this algebraically, including the trace identity. -/
namespace Commuting.Torsor.Cover
noncomputable section
variable {R S T W : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Group W] [Fintype W]
    {σ : W →* (S ≃ₐ[R] S)} {τ : W →* (T ≃ₐ[R] T)}
    (D : Cover σ) (E : Cover τ) (f : S →ₐ[R] T)
    (hf : ∀ w x, τ w (f x) = f (σ w x))

include hf in
theorem natural (x : S) : E.tr (f x) = D.tr x := by
  apply E.injective
  rw [E.trace_eq,← f.commutes,D.trace_eq,map_sum]
  exact Finset.sum_congr rfl fun w _ => hf w x

include hf D E in
theorem bijective : Function.Bijective f := by
  classical
  let u i := f (D.frame.u i)
  let v i := f (D.frame.v i)
  have h (w : W) : (∑ i, u i * τ w (v i)) = if w = 1 then 1 else 0 := by
    unfold u v
    simp_rw [hf,← map_mul,← map_sum,D.orthogonal]
    split <;> simp
  constructor
  · intro x y he
    apply D.perfect.1
    ext z
    change D.tr (x*z) = D.tr (y*z)
    rw [← D.natural E f hf,← D.natural E f hf (y*z),map_mul f,map_mul f,he]
  · intro x
    refine ⟨∑ i, E.tr (v i * x) • D.frame.u i,?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact E.expand u v h x

def compare (hf : ∀ w x, τ w (f x) = f (σ w x)) : S ≃ₐ[R] T :=
  AlgEquiv.ofBijective f (D.bijective E f hf)
end
end Commuting.Torsor.Cover
