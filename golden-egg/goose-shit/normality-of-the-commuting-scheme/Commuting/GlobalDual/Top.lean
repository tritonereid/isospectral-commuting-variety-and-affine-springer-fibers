import Commuting.GlobalDual.Layers

/-! Identification of the degree-zero dual via the top Cartan
layer. This replaces self-duality of the Borel complex by a one-sided
bound on the dual of the nilradical complex. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex DerivedCategory Ginzburg.Parameter
noncomputable section
universe u v
variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]
    {X Y B N : Koszul.Complex A} {c d : ℕ}

theorem bound_equiv (h : KProj X) (c : ℕ) :
    LineBound X c ↔ ∀ i : ℤ, 0 < i → Limits.IsZero ((dual X c).homology i) := by
  constructor
  · intro hv i hi
    exact (dual_vanish_iff h c i).mpr (hv _ (by rw [index_eq]; omega))
  · intro hv i hi
    let j := -(c:ℤ) - i
    have hz := (dual_vanish_iff h c j).mp (hv j (by dsimp [j]; omega))
    rw [show index c j = i by rw [index_eq]; dsimp [j]; omega] at hz
    exact hz

theorem LineBound.change (h : LineBound X c) (a : Q.obj X ≅ Q.obj N) :
    LineBound N c :=
  fun i hi => @Function.Injective.subsingleton _ _ _ (preLineIso a i).injective (h i hi)

variable (x : X ⟶ N) [QuasiIso x] (hx : KProj X)

def arrows (d : ℕ) : Dzero X d ≃ₗ[A] ToLine N (-↑d) :=
  (represent hx d).trans (preLineIso (asIso (Q.map x)).symm _)

theorem arrows_natural (u : X ⟶ X) (v : N ⟶ N)
    (h : Homotopy (u ≫ x) (x ≫ v)) (z : Dzero X d) :
    arrows x hx d (pull u d z) = Q.map v ≫ arrows x hx d z := by
  have he := map_homotopy h
  rw [Q.map_comp,Q.map_comp] at he
  have hn : inv (Q.map x) ≫ Q.map u = Q.map v ≫ inv (Q.map x) := by
    rw [← cancel_epi (Q.map x),IsIso.hom_inv_id_assoc,← Category.assoc,← he,
      Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  change inv (Q.map x) ≫ represent hx d (pull u _ z) =
    Q.map v ≫ inv (Q.map x) ≫ represent hx d z
  rw [represent_natural hx hx,← Category.assoc,hn,Category.assoc]

variable {F : FlagFiltration N} (L : Layers F)
    (y : Y ⟶ F.J 0) [QuasiIso y] (hy : KProj Y)
    (h : Positive (dual X c)) (he : c + F.rank = d)
namespace Layers

include hx h x in
theorem nil_bound : LineBound N c :=
  ((bound_equiv hx c).mpr h.vanish).change (asIso (Q.map x))

include L y hy h he hx x in
theorem positive (hp : Perfect Y) : Positive (dual Y d) := by
  subst d
  apply positive_dual hp
  apply (bound_equiv hy _).mp
  exact (L.bound (nil_bound x hx h)).change (asIso (Q.map y)).symm

def topLine :
    Dzero X c ≃ₗ[A] ((Q.obj N)⟦(F.rank:ℤ)⟧ ⟶ LineObj A (-↑d)) :=
  (arrows x hx c).trans (shiftLine _ _ (by omega))

def restrictTop :
    Dzero Y d ≃ₗ[A] Dzero X c :=
  ((arrows y hy d).trans (L.restrict _ (nil_bound x hx h) (by omega))).trans
    (topLine x hx he).symm

theorem restrictTop_apply (z : Dzero Y d) :
    topLine x hx he (L.restrictTop x hx y hy h he z) = L.inclusion ≫ arrows y hy d z := by
  rw [restrictTop,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply,
    restrict_apply]

theorem topLine_natural {u : X ⟶ X} {v : N ⟶ N}
    (H : Homotopy (u ≫ x) (x ≫ v)) (z : Dzero X c) :
    topLine x hx he (pull u _ z) = (Q.map v)⟦(F.rank:ℤ)⟧' ≫ topLine x hx he z := by
  rw [topLine,LinearEquiv.trans_apply,arrows_natural x hx u v H,shift_natural]
  rfl

theorem restrictTop_natural {u : X ⟶ X} {v : N ⟶ N} {a : Y ⟶ Y} {b : F.J 0 ⟶ F.J 0}
    (H : Homotopy (u ≫ x) (x ≫ v)) (G : Homotopy (a ≫ y) (y ≫ b))
    (hb : L.inclusion ≫ Q.map b = (Q.map v)⟦(F.rank:ℤ)⟧' ≫ L.inclusion)
    (z : Dzero Y d) :
    L.restrictTop x hx y hy h he (pull a d z) = pull u c (L.restrictTop x hx y hy h he z) := by
  apply (topLine x hx he).injective
  rw [restrictTop_apply,arrows_natural y hy a b G,topLine_natural x hx he H,
    restrictTop_apply,← Category.assoc,hb,Category.assoc]

end Layers
end
end Commuting.GlobalDual
