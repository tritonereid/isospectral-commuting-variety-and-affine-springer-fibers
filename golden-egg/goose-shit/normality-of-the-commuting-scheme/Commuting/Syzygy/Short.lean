import Commuting.Vanishing.Support

/-! Check a quasi-isomorphism on representatives in ModuleCat. -/
namespace Commuting.Syzygy
open CategoryTheory HomologicalComplex Function Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem short_quasi {X Y : ShortComplex (ModuleCat.{u} R)} (f : X ⟶ Y)
    (hs : ∀ y ∈ LinearMap.ker Y.g.hom, ∃ x ∈ LinearMap.ker X.g.hom,
      f.τ₂ x - y ∈ LinearMap.range Y.f.hom)
    (hi : ∀ x ∈ LinearMap.ker X.g.hom, f.τ₂ x ∈ LinearMap.range Y.f.hom →
      x ∈ LinearMap.range X.f.hom) : ShortComplex.QuasiIso f := by
  let m := ShortComplex.leftHomologyMapData f X.moduleCatLeftHomologyData
    Y.moduleCatLeftHomologyData
  have he (x : LinearMap.ker X.g.hom) : (m.φK x).val = f.τ₂ x.val :=
    ConcreteCategory.congr_hom m.commi x
  have hπ (x : LinearMap.ker X.g.hom) : m.φH ((LinearMap.range X.moduleCatToCycles).mkQ x) =
      (LinearMap.range Y.moduleCatToCycles).mkQ (m.φK x) :=
    ConcreteCategory.congr_hom m.commπ x
  apply m.quasiIso_iff.mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero m.φH.hom).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (LinearMap.range X.moduleCatToCycles).mkQ_surjective z
    have hh : (LinearMap.range Y.moduleCatToCycles).mkQ (m.φK x) = 0 := (hπ x).symm.trans hz
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hh ⊢
    obtain ⟨b,hb⟩ := hh
    obtain ⟨c,hc⟩ := hi x.val x.property ⟨b,(congrArg Subtype.val hb).trans (he x)⟩
    exact ⟨c,Subtype.ext hc⟩
  intro z
  obtain ⟨y,rfl⟩ := (LinearMap.range Y.moduleCatToCycles).mkQ_surjective z
  obtain ⟨x,hx,b,hb⟩ := hs y.val y.property
  let t : LinearMap.ker X.g.hom := ⟨x,hx⟩
  refine ⟨(LinearMap.range X.moduleCatToCycles).mkQ t,(hπ t).trans ?_⟩
  change (LinearMap.range Y.moduleCatToCycles).mkQ (m.φK t) =
    (LinearMap.range Y.moduleCatToCycles).mkQ y
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨b,Subtype.ext ?_⟩
  rw [Submodule.coe_sub,he]
  exact hb

theorem quasi {X Y : Koszul.Complex R} (f : X ⟶ Y)
    (hs : ∀ i, ∀ y ∈ Z Y i, ∃ x ∈ Z X i, f.f i x - y ∈ B Y i)
    (hi : ∀ i, ∀ x ∈ Z X i, f.f i x ∈ B Y i → x ∈ B X i) : QuasiIso f := by
  constructor
  intro i
  rw [quasiIsoAt_iff' f (i-1) i (i+1) (by simp) (by simp)]
  exact short_quasi _ (hs i) (hi i)

end
end Commuting.Syzygy
