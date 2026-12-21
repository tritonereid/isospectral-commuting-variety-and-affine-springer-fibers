import Commuting.GlobalDual.Ordered
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Determinant

/-! Evaluation of an affine chain model at one flag. It is enough
to know its ordinary restriction to a single exterior degree, at a
single point (x,0). The chain differential at this point is zero. -/
namespace Commuting.GlobalDual.Restriction
open Module LieAlgebra
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] {e : Basis ι₀ k L} {Y : Koszul.Complex (Ambient ι₀ k)}
    (ρ : Restriction e Y) (x : L) (U : Submodule k L) (r : ℕ)

/-- Restriction of exterior forms to the subspace U. -/
structure Point where
  eval : low Y r →ₛₗ[(pairEval e x 0).toRingHom] ↥(⋀[k]^r (Dual k U))
  kills : ∀ z : low Y (r+1), eval (δ Y r z) = 0
  natural : ∀ α : Fin r → Dual k L, eval (ρ.f r (ordered e α)) =
    exteriorPower.ιMulti k r (fun i => (α i).comp U.subtype)

variable {ρ x U r}

def Point.restrict (p : ρ.Point x U r) {V : Submodule k L} (h : V ≤ U) :
    ρ.Point x V r where
  eval := (exteriorPower.map r (Submodule.inclusion h).dualMap).comp p.eval
  kills z := by rw [LinearMap.comp_apply,p.kills,map_zero]
  natural α := by
    rw [LinearMap.comp_apply,p.natural,exteriorPower.map_apply_ιMulti]
    rfl

theorem visible_of_ordered (α : Fin r → Dual k L)
    (μ : Detector (pairEval e x 0).toRingHom Y r) (hv : μ.eval (ρ.f r (ordered e α)) ≠ 0) :
    ρ.Visible x (List.ofFn α) := by
  suffices ∀ (s : List (Dual k L)) (m : ℕ) (v : Wedge ι₀ k m),
      s.length = m → word e s = v.val →
      ∀ ν : Detector (pairEval e x 0).toRingHom Y m, ν.eval (ρ.f m v) ≠ 0 → ρ.Visible x s from
    this _ _ _ List.length_ofFn (word_ofFn e α) μ hv
  intro s m v he hs ν hn
  subst m
  have eq : wedge e s = v := Subtype.ext hs
  exact ⟨ν,by rw [value,eq]; exact hn⟩

section
variable [FiniteDimensional k L]
    (p : ρ.Point x U (finrank k U))

include p in
/-- Evaluate the top exterior form of the centralizer on a dual basis.
The lifts of that basis can be chosen to vanish on the image of ad x. -/
theorem seed (hc : IsCompl U (LinearMap.range (ad k L x))) :
    ∃ s : List (Dual k L), ρ.Visible x s ∧ s.length = finrank k U ∧
      ∀ a ∈ s, ∀ y, a ⁅x,y⁆ = 0 := by
  let b := (Module.finBasis k U).dualBasis
  let π := U.linearProjOfIsCompl _ hc
  let α : Fin (finrank k U) → Dual k L := fun i => (b i).comp π
  have ha : (fun i => (α i).comp U.subtype) = ⇑b := by
    funext i
    ext u
    exact congrArg (b i) (Submodule.linearProjOfIsCompl_apply_left hc u)
  let f := exteriorPower.alternatingMapLinearEquiv b.det
  let μ : Detector (pairEval e x 0).toRingHom Y (finrank k U) :=
    ⟨f.comp p.eval,fun y => by rw [LinearMap.comp_apply,p.kills,map_zero]⟩
  refine ⟨List.ofFn α,visible_of_ordered α μ ?_,List.length_ofFn,?_⟩
  · change f (p.eval _) ≠ 0
    rw [p.natural,ha,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,b.det_self]
    exact one_ne_zero
  · intro a ha' y
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha'
    change b i (π ⁅x,y⁆) = 0
    have hz : π ⁅x,y⁆ = 0 := Submodule.linearProjOfIsCompl_apply_right' hc _ ⟨y,rfl⟩
    rw [hz,map_zero]

include p in
theorem detect_top (hp : Perfect Y) (hk : LinearMap.ker (ad k L x) = U)
    (hc : IsCompl U (LinearMap.range (ad k L x))) :
    ∃ t : List (Dual k L), t.length = Fintype.card ι₀ ∧ ρ.Visible x t := by
  obtain ⟨s,hs,hlen,h⟩ := seed p hc
  exact ρ.centralizer x hp s hs h (by rwa [hk])
end

end
end Commuting.GlobalDual.Restriction
