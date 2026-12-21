import Commuting.ExteriorSplit
import Commuting.GlobalDual.Line

/-! Constant exterior forms, obtained by extending linear forms
on the Lie algebra to the coefficient algebra of the bracket. -/
namespace Commuting.GlobalDual
open Module Exterior ExteriorAlgebra
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] (e : Basis ι₀ k L)

abbrev E (ι₀ k : Type u) [Field k] := ι₀ → Ambient ι₀ k
abbrev Wedge (ι₀ k : Type u) [Field k] (n : ℕ) := ↥(⋀[Ambient ι₀ k]^n (E ι₀ k))

def form (ℓ : Dual k L) : E ι₀ k := fun i => MvPolynomial.C (ℓ (e i))

def word : List (Dual k L) → ExteriorAlgebra (Ambient ι₀ k) (E ι₀ k)
  | [] => 1
  | ℓ :: s => ι _ (form e ℓ) * word s

omit [Fintype ι₀] in
theorem degree (s : List (Dual k L)) : word e s ∈ ⋀[Ambient ι₀ k]^s.length (E ι₀ k) := by
  induction s with
  | nil => rw [word,List.length_nil,exteriorPower,pow_zero]; exact Submodule.one_le.mp le_rfl
  | cons a s h =>
    rw [word,List.length_cons,exteriorPower,pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) h

def wedge (s : List (Dual k L)) : Wedge ι₀ k s.length := ⟨word e s,degree e s⟩

variable {B : Type u} [CommRing B] (ψ : Ambient ι₀ k →+* B)

theorem word_zero (s : List (Dual k L)) (h : ∀ ℓ ∈ s, ψ (dMinusOne e (form e ℓ)) = 0)
    (f : ExteriorAlgebra (Ambient ι₀ k) (E ι₀ k) →ₛₗ[ψ] B) :
    f (contraction (dMinusOne e) (word e s)) = 0 := by
  induction s generalizing f with
  | nil =>
    simp [word,contraction]
  | cons ℓ s ih =>
    rw [word,generator,map_sub,f.map_smulₛₗ,h ℓ (by simp),zero_smul]
    let g := f.comp (LinearMap.mul (Ambient ι₀ k) _ (ι _ (form e ℓ)))
    exact sub_eq_zero.mpr (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) g).symm

theorem word_step (ℓ : Dual k L) (s : List (Dual k L))
    (h : ∀ a ∈ s, ψ (dMinusOne e (form e a)) = 0)
    (f : Wedge ι₀ k s.length →ₛₗ[ψ] B) :
    f (differential (dMinusOne e) s.length (wedge e (ℓ :: s))) =
      ψ (dMinusOne e (form e ℓ)) * f (wedge e s) := by
  let g := f.comp (Splitting.piece (Ambient ι₀ k) (E ι₀ k) s.length)
  have he (x : Wedge ι₀ k s.length) : g x.val = f x := congrArg f (Splitting.piece_eq _ x)
  rw [← he,← he]
  change g (contraction (dMinusOne e) (word e (ℓ :: s))) = _ * g (word e s)
  rw [word,generator,map_sub,g.map_smulₛₗ,smul_eq_mul]
  refine sub_eq_self.mpr ?_
  exact word_zero e ψ s h (g.comp (LinearMap.mul (Ambient ι₀ k) _ (ι _ (form e ℓ))))

end
end Commuting.GlobalDual
