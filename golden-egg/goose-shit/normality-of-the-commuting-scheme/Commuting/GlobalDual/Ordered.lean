import Commuting.GlobalDual.Extend
import Commuting.GlobalDual.Transpose
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Passing between list notation for the successive line arguments
and alternating maps indexed by Fin n. -/
namespace Commuting.GlobalDual
open Module Exterior CategoryTheory
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] (e : Basis ι₀ k L)
    {Y : Koszul.Complex (Ambient ι₀ k)} {n : ℕ}

def ordered (α : Fin n → Dual k L) : Wedge ι₀ k n :=
  exteriorPower.ιMulti _ n (form e ∘ α)

omit [Fintype ι₀] in
theorem word_ofFn (α : Fin n → Dual k L) :
    word e (List.ofFn α) = (ordered e α).val := by
  induction n with
  | zero => rw [List.ofFn_zero,word]; exact (ExteriorAlgebra.ιMulti_zero_apply (form e ∘ α)).symm
  | succ n ih =>
    rw [List.ofFn_succ,word,ih]
    exact (ExteriorAlgebra.ιMulti_succ_apply (form e ∘ α)).symm

omit [Fintype ι₀] in
theorem wedge_eq (s : List (Dual k L)) : wedge e s = ordered e s.get :=
  Subtype.ext (by
    have h := word_ofFn e s.get
    rw [List.ofFn_get] at h
    exact h)

namespace Restriction
variable {e} (ρ : Restriction e Y)

theorem visible_iff (x : L) (s : List (Dual k L)) :
    ρ.Visible x s ↔ ∃ μ : Detector (pairEval e x 0).toRingHom Y s.length,
      μ.eval (ρ.f _ (ordered e s.get)) ≠ 0 := by
  rw [Visible,value,wedge_eq]

theorem ordered_closed {B : Type u} [CommRing B] (ψ : Ambient ι₀ k →+* B)
    (h : bracketIdeal e ≤ RingHom.ker ψ) (α : Fin n → Dual k L) :
    Closed ψ Y n (ρ.f n (ordered e α)) := by
  suffices ∀ (s : List (Dual k L)) (m : ℕ) (v : Wedge ι₀ k m),
      s.length = m → word e s = v.val → Closed ψ Y m (ρ.f m v) from
    this (List.ofFn α) _ _ (List.length_ofFn) (word_ofFn e α)
  intro s m v he hv
  subst m
  have heq : wedge e s = v := Subtype.ext hv
  rw [← heq]
  exact ρ.closed s ψ h

def paired (P : Y ⟶ dual Y n) (α : Fin n → Dual k L) :
    Y.homology 0 →ₗ[Ambient ι₀ k] Coord e :=
  transpose P (ρ.f _ (ordered e α)) (ρ.ordered_closed (algebraMap _ (Coord e))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx) _)

theorem paired_class (P : Y ⟶ dual Y n) (α : Fin n → Dual k L)
    (z : Ginzburg.Parameter.Z Y 0) :
    ρ.paired P α (classMap Y z) =
      Ideal.Quotient.mk _ (bilinear P z.val (ρ.f _ (ordered e α))) :=
  transpose_class _ _ _ _

theorem paired_nonzero (P : Y ⟶ dual Y n) [QuasiIso P] (hp : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → CategoryTheory.Limits.IsZero (Y.homology i))
    (x : L) (s : List (Dual k L)) (hs : s.length = n) (hv : ρ.Visible x s) :
    ∃ (α : Fin n → Dual k L) (z : Y.homology 0),
      point e x 0 (lie_zero _) (ρ.paired P α z) ≠ 0 := by
  subst n
  obtain ⟨μ,hμ⟩ := (ρ.visible_iff x s).mp hv
  have surj : Function.Surjective (pairEval e x 0).toRingHom :=
    fun c => ⟨MvPolynomial.C c,by change pairEval e x 0 _ = c; simp [pairEval]⟩
  obtain ⟨z,hz⟩ := transpose_detects P (ρ.f _ (ordered e s.get))
    (ρ.ordered_closed (algebraMap _ (Coord e)) (fun _ hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hx) _) hp van (point e x 0 (lie_zero _))
    (fun _ => rfl) surj μ
  exact ⟨s.get,classMap Y z,fun h => hμ (hz.symm.trans h)⟩

end Restriction
end
end Commuting.GlobalDual
