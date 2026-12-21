import Commuting.GlobalDual.Action
import Commuting.GlobalDual.Axis
import Commuting.GlobalDual.Ordered

/-!
The same first-coefficient construction works simultaneously for
all chain endomorphisms. Consequently the detector keeps track of
every marking function during the passage to the top exterior power.
-/
namespace Commuting.GlobalDual
open CategoryTheory Module Polynomial
noncomputable section
universe u
section
variable {A k : Type u} [CommRing A] [CommRing k] {φ : A →+* k}
    {Y : Koszul.Complex A} {n : ℕ}

theorem Detector.transport (μ : Detector φ Y n) [Module.Projective A (low Y n)]
    (ψ : A →+* k[X]) (h : ∀ a, constantCoeff (ψ a) = φ a)
    (v : low Y n) (w : low Y (n+1))
    (hw : ∀ f : low Y n →ₛₗ[ψ] k[X], f (δ Y n w) = X * f v) :
    ∃ ν : Detector φ Y (n+1), ∀ u : Y ⟶ Y,
      ν.eval (negAction u (n+1) w) = μ.eval (negAction u n v) := by
  obtain ⟨p,hp⟩ := lift_semilinear μ.eval ψ constantCoeff h
    (fun x => ⟨C x,by simp⟩)
  let l : low Y (n+1) →ₛₗ[φ] k := {
    toFun := fun z => (p (δ Y n z)).coeff 1
    map_add' := fun x y => by rw [map_add,map_add,coeff_add]
    map_smul' := fun a x => by
      rw [map_smul,p.map_smulₛₗ,smul_eq_mul,Detector.first_mul _ _ ((hp _).trans (μ.kills _)),h]
      rfl }
  refine ⟨⟨l,fun z => ?_⟩,fun u => ?_⟩
  · change (p (δ Y n (δ Y (n+1) z))).coeff 1 = 0
    rw [δδ,map_zero,coeff_zero]
  · change (p (δ Y n (negAction u (n+1) w))).coeff 1 = _
    have e : p (negAction u n (δ Y n w)) = X * p (negAction u n v) :=
      hw (p.comp (negAction u n))
    rw [negAction_comm,e,coeff_X_mul]
    exact hp _

/-- Detection with a prescribed eigenvalue for a collection of
chain maps on the fibre. -/
def DetectedAt (φ : A →+* k) (Λ : (Y ⟶ Y) → k → Prop) (n : ℕ) (v : low Y n) : Prop :=
  ∃ μ : Detector φ Y n, μ.eval v ≠ 0 ∧
    ∀ (u : Y ⟶ Y) (c : k), Λ u c → μ.eval (negAction u n v) = c * μ.eval v

end
namespace Restriction
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] {e : Basis ι₀ k L} {Y : Koszul.Complex (Ambient ι₀ k)}
    {φ : Ambient ι₀ k →+* k} {Λ : (Y ⟶ Y) → k → Prop}
    (ρ : Restriction e Y)

theorem push (hp : Perfect Y) (s : List (Dual k L))
    (hv : DetectedAt φ Λ s.length (ρ.value s))
    (w : L) (D : Line e φ w) (h : ∀ a ∈ s, a w = 0)
    (ℓ : Dual k L) (hl : ℓ w = 1) :
    DetectedAt φ Λ (ℓ :: s).length (ρ.value (ℓ :: s)) := by
  letI := hp.projective (-↑s.length)
  obtain ⟨μ,hμ,hm⟩ := hv
  have he (p : low Y s.length →ₛₗ[D.ψ] k[X]) :
      p (δ Y s.length (ρ.value (ℓ :: s))) = X * p (ρ.value s) := by
    have hh (a : Dual k L) (ha : a ∈ s) : D.ψ (dMinusOne e (form e a)) = 0 := by
      rw [D.bracket,h a ha,map_zero,mul_zero]
    have hs := word_step e D.ψ ℓ s hh (p.comp (ρ.f s.length))
    rw [D.bracket,hl,map_one,mul_one] at hs
    change p (δ Y s.length (ρ.f (s.length+1) (wedge e (ℓ :: s)))) = _
    rw [ρ.comm]
    exact hs
  obtain ⟨ν,hν⟩ := μ.transport D.ψ D.origin _ _ he
  have hn : ν.eval (ρ.value (ℓ :: s)) = μ.eval (ρ.value s) := hν (𝟙 Y)
  exact ⟨ν,mt (hn.symm.trans ·) hμ,fun u c hc =>
    (hν u).trans ((hm u c hc).trans (congrArg (c * ·) hn.symm))⟩

end Restriction
end
end Commuting.GlobalDual
