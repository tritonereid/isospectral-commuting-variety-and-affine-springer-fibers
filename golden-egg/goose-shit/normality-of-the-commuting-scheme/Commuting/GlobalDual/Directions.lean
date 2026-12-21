import Commuting.GlobalDual.LocalTrace
import Commuting.GlobalDual.Cartan

/-! Construct the complementary directions for all the simultaneous
Cartan pairs, using either regular coordinate. -/
namespace Commuting.GlobalDual
open CategoryTheory Module LieAlgebra Flag
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (g : L ≃ₗ⁅k⁆ L) (a b : H)

def inclusion (U : LieSubalgebra k L) : U →ₗ[k] L :=
  g.toLinearEquiv.toLinearMap.comp U.toSubmodule.subtype

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [HasCentralRadical k L] in
theorem inclusion_apply (U : LieSubalgebra k L) (y : U) : inclusion g U y = g y := rfl

theorem directions (h : Flag.Regular H a ∨ Flag.Regular H b) :
    Nonempty (Transverse (pairEval e (g a) (g b)).toRingHom (inclusion g H) e) := by
  obtain ⟨q,hq,hr⟩ : ∃ q : H, (q = a ∨ q = b) ∧ Flag.Regular H q := by
    rcases h with h | h
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨b,Or.inr rfl,h⟩
  obtain ⟨hk,hc⟩ := split_cartan q hr
  let U := LinearMap.range (ad k L (q:L))
  let f := g.toLinearEquiv
  let π := H.toSubmodule.linearProjOfIsCompl U hc
  have hab : ⁅g a,g b⁆ = 0 := by
    rw [← LieEquiv.map_lie,zero_on_cartan H (Reductive.diagonal H) a.property b.property]
    exact f.map_zero
  refine ⟨⟨U.map f.toLinearMap,π.comp f.symm.toLinearMap,?_,?_,?_,?_⟩⟩
  · intro z
    change π (f.symm (f (z:L))) = z
    rw [f.symm_apply_apply]
    exact Submodule.linearProjOfIsCompl_apply_left hc z
  · rintro _ ⟨w,hw,rfl⟩
    change π (f.symm (f w)) = 0
    rw [f.symm_apply_apply]
    exact Submodule.linearProjOfIsCompl_apply_right' hc w hw
  · rw [← (f.submoduleMap U).finrank_eq]
    have he := (ad k L (q:L)).finrank_range_add_finrank_ker
    rw [hk,finrank_eq_card_basis e] at he
    exact he
  · rintro _ ⟨w,⟨y,rfl⟩,rfl⟩
    change Nonempty (Line _ _ (g ⁅(q:L),y⁆))
    rw [LieEquiv.map_lie]
    exact along _ _ _ _ _ hab (hq.imp (fun he => by rw [he]) (fun he => by rw [he]))

end
end Commuting.GlobalDual
