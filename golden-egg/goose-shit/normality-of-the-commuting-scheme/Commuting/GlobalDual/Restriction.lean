import Commuting.GlobalDual.Bracket

/-! Chain-level restriction from the actual bracket Koszul algebra.
On a line through (x,0), a new exterior factor can be detected by
the first coefficient of the differential. -/
namespace Commuting.GlobalDual
open CategoryTheory Module Exterior
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] (e : Basis ι₀ k L) (Y : Koszul.Complex (Ambient ι₀ k))

/-- The source complex is concentrated in degrees ≤ 0. -/
structure Restriction where
  f : ∀ n, Wedge ι₀ k n →ₗ[Ambient ι₀ k] low Y n
  zero : ∀ v, Y.d (0:ℤ) 1 (f 0 v) = 0
  comm : ∀ n v, δ Y n (f (n+1) v) = f n (differential (dMinusOne e) n v)

namespace Restriction
variable {e Y} (ρ : Restriction e Y)
    (x : L) (s : List (Dual k L))

def value (s : List (Dual k L)) := ρ.f s.length (wedge e s)
def Visible : Prop :=
  ∃ μ : Detector (pairEval e x 0).toRingHom Y s.length, μ.eval (ρ.value s) ≠ 0

/-- At a fixed point, detection climbs by one degree whenever an
available bracket direction annihilates the preceding exterior factors. -/
theorem step (hp : Perfect Y) (vis : ρ.Visible x s)
    (y : L) (h : ∀ a ∈ s, a ⁅x,y⁆ = 0) (ℓ : Dual k L) (hl : ℓ ⁅x,y⁆ = 1) :
    ρ.Visible x (ℓ :: s) := by
  letI := hp.projective (-↑s.length)
  obtain ⟨μ,hμ⟩ := vis
  have he (p : low Y s.length →ₛₗ[(line e x y).toRingHom] Polynomial k) :
      p (δ Y s.length (ρ.value (ℓ :: s))) = Polynomial.X * p (ρ.value s) := by
    have hh (a : Dual k L) (ha : a ∈ s) :
        (line e x y).toRingHom (dMinusOne e (form e a)) = 0 := by
      change line e x y _ = 0
      rw [line_form,h a ha,map_zero,mul_zero]
    have hq : (line e x y).toRingHom (dMinusOne e (form e ℓ)) = Polynomial.X := by
      change line e x y _ = _
      rw [line_form,hl,map_one,mul_one]
    have w := word_step e (line e x y).toRingHom ℓ s hh (p.comp (ρ.f s.length))
    rw [hq] at w
    change p (δ Y s.length (ρ.f (s.length+1) (wedge e (ℓ :: s)))) = _
    rw [ρ.comm]
    exact w
  obtain ⟨ν,hν⟩ := μ.raise (line e x y).toRingHom (line_zero e x y) (ρ.value s)
    (ρ.value (ℓ :: s)) he
  exact ⟨ν,hν.symm ▸ hμ⟩

/-- The image of every constant word is closed modulo the bracket
ideal. This checks the boundary term of the global transpose. -/
theorem closed {B : Type u} [CommRing B] (ψ : Ambient ι₀ k →+* B)
    (h : bracketIdeal e ≤ RingHom.ker ψ) :
    Closed ψ Y s.length (ρ.value s) := by
  unfold Closed
  cases s with
  | nil =>
    intro f
    change ψ (f (Y.d (0:ℤ) 1 (ρ.f 0 _))) = 0
    rw [ρ.zero,map_zero,map_zero]
  | cons ℓ s =>
    have hi : index (ℓ :: s).length (-1) = -↑s.length := by rw [index_eq,List.length_cons]; omega
    rw [hi]
    intro f
    change ψ (f (δ Y s.length (ρ.f (s.length+1) _))) = 0
    rw [ρ.comm]
    let g : Wedge ι₀ k s.length →ₛₗ[ψ] B := {
      toFun := fun z => ψ (f (ρ.f s.length z))
      map_add' := fun a b => by rw [map_add,map_add,map_add]
      map_smul' := fun a b => by rw [map_smul,map_smul,smul_eq_mul,map_mul]; rfl }
    have h0 (a : Dual k L) : ψ (dMinusOne e (form e a)) = 0 := h (form_boundary e a)
    exact (word_step e ψ ℓ s (fun a _ => h0 a) g).trans (by rw [h0,zero_mul])

end Restriction
end
end Commuting.GlobalDual
