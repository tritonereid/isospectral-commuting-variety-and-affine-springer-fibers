import Commuting.GlobalDual.Restriction
import Mathlib.Algebra.Lie.OfAssociative

/-! Raising an exterior class to top degree. At each stage the
previously used forms impose strictly fewer conditions than the
dimension of the available transverse bracket directions. -/
namespace Commuting.GlobalDual
open Module LieAlgebra
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] {e : Basis ι₀ k L} {Y : Koszul.Complex (Ambient ι₀ k)}

theorem direction (U : Submodule k L) (z : List (Dual k L)) (hz : z.length < finrank k U) :
    ∃ u : U, u.val ≠ 0 ∧ ∀ a ∈ z, a u.val = 0 := by
  let f : U →ₗ[k] (Fin z.length → k) :=
    LinearMap.pi (fun i => (z.get i).comp U.subtype)
  have hn : ¬Function.Injective f := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (f := f) h
    rw [finrank_pi,Fintype.card_fin] at le
    exact not_lt_of_ge le hz
  obtain ⟨u,hu⟩ := not_forall.mp (mt (injective_iff_map_eq_zero f).mpr hn)
  obtain ⟨hz,hu⟩ := _root_.not_imp.mp hu
  refine ⟨u,fun he => hu (Subtype.ext he),?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact congrFun hz i

theorem normalize_form {w : L} (hw : w ≠ 0) : ∃ ℓ : Dual k L, ℓ w = 1 := by
  obtain ⟨a,ha⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k w).mp hw)
  exact ⟨(a w)⁻¹ • a,inv_mul_cancel₀ ha⟩

namespace Restriction
variable (ρ : Restriction e Y) (x : L)

theorem extend (hp : Perfect Y) (s : List (Dual k L)) (vis : ρ.Visible x s)
    (U : Submodule k L) (hu : U ≤ LinearMap.range (ad k L x))
    (h : ∀ a ∈ s, ∀ u ∈ U, a u = 0) (m : ℕ) (hm : m ≤ finrank k U) :
    ∃ z : List (Dual k L), z.length = m ∧ ρ.Visible x (z ++ s) := by
  induction m with
  | zero => exact ⟨[],rfl,vis⟩
  | succ m ih =>
    obtain ⟨z,hz,hv⟩ := ih (by omega)
    obtain ⟨u,hn,he⟩ := direction U z (by omega)
    obtain ⟨y,hy⟩ := hu u.property
    change ⁅x,y⁆ = u.val at hy
    obtain ⟨ℓ,hℓ⟩ := normalize_form (k := k) hn
    refine ⟨ℓ :: z,by rw [List.length_cons,hz],ρ.step x (z ++ s) hp hv y ?_ ℓ (hy.symm ▸ hℓ)⟩
    intro a ha
    rw [hy]
    rcases List.mem_append.mp ha with ha | ha
    · exact he a ha
    · exact h a ha _ u.property

/-- The case where the seed is the top form of the centralizer
and the given forms all vanish on the image of the adjoint map. -/
theorem centralizer [FiniteDimensional k L] (hp : Perfect Y)
    (s : List (Dual k L)) (vis : ρ.Visible x s)
    (h : ∀ a ∈ s, ∀ y, a ⁅x,y⁆ = 0)
    (hs : s.length = finrank k (LinearMap.ker (ad k L x))) :
    ∃ t : List (Dual k L), t.length = Fintype.card ι₀ ∧ ρ.Visible x t := by
  let U := LinearMap.range (ad k L x)
  obtain ⟨z,hz,hv⟩ := ρ.extend x hp s vis U le_rfl (by
    intro a ha _ hy
    obtain ⟨y,rfl⟩ := hy
    exact h a ha y) _ le_rfl
  refine ⟨z ++ s,?_,hv⟩
  rw [List.length_append,hz,hs]
  exact (ad k L x).finrank_range_add_finrank_ker.trans (finrank_eq_card_basis e)

end Restriction
end
end Commuting.GlobalDual
