import Commuting.GlobalDual.Top
import Commuting.GlobalDual.DualOps

/-! Naturality of the top layer suffices to transport an adjointness
identity on the nilradical complex to the dual Borel cohomology. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex DerivedCategory Ginzburg.Parameter
noncomputable section
universe u v
variable {A : Type u} [CommRing A] {X Y N : Koszul.Complex A} {c d : ℕ}

def Adjoint (P : X ⟶ dual X c) (u : X ⟶ X) : Prop :=
  homologyMap (u ≫ P) 0 = homologyMap (P ≫ dualAction u c) 0

theorem adjoint_of_homotopy {P : X ⟶ dual X c} {u : X ⟶ X}
    (h : Homotopy (u ≫ P) (P ≫ dualAction u c)) : Adjoint P u :=
  h.homologyMap_eq 0

variable {T : Type u} [CommRing T] [Algebra A T] {t : T}
    (P : X ⟶ dual X c) [QuasiIso P] (J : X.homology 0 ≃ₗ[A] T)

def dualIdentification : T ≃ₗ[A] Dzero X c :=
  J.symm.trans (isoOfQuasiIsoAt P 0).toLinearEquiv

theorem adjoint_acts {u : X ⟶ X} (hm : Multiplies J u t) (ha : Adjoint P u) :
    Acts (dualIdentification P J) u t := by
  rw [Adjoint,homologyMap_comp,homologyMap_comp] at ha
  rw [multiplies_iff] at hm
  intro z
  have he : J.symm (t * z) = homologyMap u 0 (J.symm z) := by
    apply J.injective
    rw [hm,J.apply_symm_apply,J.apply_symm_apply]
  change homologyMap (dualAction u c) 0 (homologyMap P 0 (J.symm z)) =
    homologyMap P 0 (J.symm (t * z))
  rw [he]
  exact (ConcreteCategory.congr_hom ha (J.symm z)).symm

namespace Layers
variable {F : FlagFiltration N} (L : Layers F)
    (v : N ⟶ N) (b : F.J 0 ⟶ F.J 0)

/-- The operator preserves the last nonzero filtration term, with
its prescribed action on the highest exterior power. -/
def Preserves : Prop :=
  ∃ w : F.J F.rank ⟶ F.J F.rank,
    toBase F F.rank ≫ b = w ≫ toBase F F.rank ∧
    w ≫ F.proj F.rank ≫ L.top.hom = F.proj F.rank ≫ L.top.hom ≫ v⟦(F.rank:ℤ)⟧'

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)]

theorem preserves_inclusion (h : L.Preserves v b) :
    L.inclusion ≫ Q.map b = (Q.map v)⟦(F.rank:ℤ)⟧' ≫ L.inclusion := by
  obtain ⟨w,hw,hv⟩ := h
  have hn : Q.map w ≫ L.topIso.hom = L.topIso.hom ≫ (Q.map v)⟦(F.rank:ℤ)⟧' := by
    change Q.map w ≫ Q.map (F.proj F.rank) ≫ Q.map L.top.hom ≫
      (Q.commShiftIso (F.rank:ℤ)).hom.app N =
      (Q.map (F.proj F.rank) ≫ Q.map L.top.hom ≫ (Q.commShiftIso (F.rank:ℤ)).hom.app N) ≫ _
    have hm := congrArg Q.map hv
    simp only [Q.map_comp] at hm
    have he := (Q.commShiftIso (F.rank:ℤ)).hom.naturality v
    change Q.map (v⟦(F.rank:ℤ)⟧') ≫ _ = _ ≫ (Q.map v)⟦(F.rank:ℤ)⟧' at he
    rw [← Category.assoc (Q.map (F.proj F.rank)),← Category.assoc (Q.map w),hm]
    simp only [Category.assoc,he]
  rw [inclusion,Category.assoc,← Q.map_comp,hw,Q.map_comp,
    ← Category.assoc L.topIso.inv,← cancel_epi L.topIso.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc L.topIso.hom,← hn,Category.assoc,Iso.hom_inv_id_assoc]

variable (x : X ⟶ N) [QuasiIso x] (hx : KProj X)
    (y : Y ⟶ F.J 0) [QuasiIso y] (hy : KProj Y)
    (h : Positive (dual X c)) (he : c + F.rank = d)

theorem acts {a : Y ⟶ Y} {u : X ⟶ X} (K : T ≃ₗ[A] Dzero X c)
    (hu : Acts K u t) (H : Homotopy (u ≫ x) (x ≫ v))
    (G : Homotopy (a ≫ y) (y ≫ b)) (hb : L.Preserves v b) :
    Acts (K.trans (L.restrictTop x hx y hy h he).symm) a t := by
  intro z
  apply (L.restrictTop x hx y hy h he).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    L.restrictTop_natural x hx y hy h he H G (L.preserves_inclusion v b hb),
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hu]

end Layers
end
end Commuting.GlobalDual
