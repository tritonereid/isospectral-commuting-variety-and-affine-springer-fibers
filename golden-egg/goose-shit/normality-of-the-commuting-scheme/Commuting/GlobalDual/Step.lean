import Commuting.GlobalDual.Classes

/-! The lifting step against a quasi-isomorphism. For each cocycle a
in Y and primitive b of q a in Z, the primitive of a and a correction
to b can be chosen simultaneously and linearly in a projective
parameter. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {A : Type u} [CommRing A]

theorem short_inj {Y Z : ShortComplex (ModuleCat.{u} A)} (q : Y ⟶ Z)
    (hq : ShortComplex.QuasiIso q) (a : Y.X₂) (ha : Y.g a = 0)
    (b : Z.X₁) (hb : q.τ₂ a = Z.f b) : ∃ c : Y.X₁, Y.f c = a := by
  let m := ShortComplex.leftHomologyMapData q Y.moduleCatLeftHomologyData
    Z.moduleCatLeftHomologyData
  haveI : IsIso m.φH := m.quasiIso_iff.mp hq
  let z : LinearMap.ker Y.g.hom := ⟨a,ha⟩
  have h : Y.moduleCatLeftHomologyData.π z = 0 := by
    apply (ModuleCat.mono_iff_injective m.φH).mp inferInstance
    rw [map_zero]
    refine (ConcreteCategory.congr_hom m.commπ z).trans ?_
    change (LinearMap.range Z.moduleCatToCycles).mkQ (m.φK z) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨b,Subtype.ext ?_⟩
    have he : (m.φK z).val = q.τ₂ a := ConcreteCategory.congr_hom m.commi z
    exact (he.trans hb).symm
  change (LinearMap.range Y.moduleCatToCycles).mkQ z = 0 at h
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,congrArg Subtype.val hc⟩

variable {Y Z : Koszul.Complex A} (q : Y ⟶ Z) [QuasiIso q]

theorem primitive {l i j u : ℤ} (hl : l + 1 = i) (hi : i + 1 = j) (hj : j + 1 = u)
    (a : Y.X j) (ha : Y.d j u a = 0) (b : Z.X i) (hb : q.f j a = Z.d i j b) :
    ∃ c : Y.X i, Y.d i j c = a ∧ ∃ d : Z.X l, q.f i c - Z.d l i d = b := by
  have h₁ := (quasiIsoAt_iff' q i j u ((ComplexShape.up ℤ).prev_eq' hi) ((ComplexShape.up ℤ).next_eq' hj)).mp inferInstance
  obtain ⟨x,hx⟩ := short_inj _ h₁ a ha b hb
  change Y.d i j x = a at hx
  have h₂ := (quasiIsoAt_iff' q l i j ((ComplexShape.up ℤ).prev_eq' hl) ((ComplexShape.up ℤ).next_eq' hi)).mp inferInstance
  have hz : Z.d i j (b - q.f i x) = 0 := by
    rw [map_sub,show Z.d i j (q.f i x) = q.f j (Y.d i j x) from
      ConcreteCategory.congr_hom (q.comm _ _) x,hx,hb,sub_self]
  obtain ⟨y,hy,d,hd⟩ := short_surj _ h₂ (b - q.f i x) hz
  change Y.d i j y = 0 at hy
  change q.f i y - (b - q.f i x) = Z.d l i d at hd
  change Y.X i at x y
  refine ⟨x + y,by rw [map_add,hx,hy,add_zero],d,?_⟩
  rw [map_add,← hd]
  abel

variable {V : Type u} [AddCommGroup V] [Module A V] [Module.Projective A V]

theorem lift_primitive {l i j u : ℤ} (hl : l + 1 = i) (hi : i + 1 = j) (hj : j + 1 = u)
    (a : V →ₗ[A] Y.X j) (ha : ∀ x, Y.d j u (a x) = 0)
    (b : V →ₗ[A] Z.X i) (hb : ∀ x, q.f j (a x) = Z.d i j (b x)) :
    ∃ (c : V →ₗ[A] Y.X i) (d : V →ₗ[A] Z.X l),
      ∀ x, Y.d i j (c x) = a x ∧ q.f i (c x) = b x + Z.d l i (d x) := by
  let L : (Y.X i × Z.X l) →ₗ[A] (Y.X j × Z.X i) :=
    ((Y.d i j).hom.comp (LinearMap.fst _ _ _)).prod
      ((q.f i).hom.coprod (-(Z.d l i).hom))
  have h (x : V) : (a.prod b) x ∈ LinearMap.range L := by
    obtain ⟨c,hc,d,hd⟩ := primitive q hl hi hj (a x) (ha x) (b x) (hb x)
    exact ⟨(c,d),Prod.ext hc ((sub_eq_add_neg _ _).symm.trans hd)⟩
  obtain ⟨g,hg⟩ := projective_lifting_property L.rangeRestrict
    ((a.prod b).codRestrict _ h) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  refine ⟨(LinearMap.fst _ _ _).comp g,(LinearMap.snd _ _ _).comp g,fun x => ?_⟩
  have he : L (g x) = (a x,b x) := congrArg Subtype.val (DFunLike.congr_fun hg x)
  refine ⟨congrArg Prod.fst he,sub_eq_iff_eq_add.mp ?_⟩
  rw [sub_eq_add_neg]
  exact congrArg Prod.snd he

end
end Commuting.GlobalDual
