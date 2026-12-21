import Commuting.GlobalDual.Tower
import Commuting.GlobalDual.Descent
import Commuting.FibreModel.Via

/-! Forget the two Cartan coordinates only after constructing the
filtered complex. All multiplications by elements of the marked
ring preserve the highest filtration term. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module FibreModel
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (θ : A →+* R)
    {N B : Koszul.Complex R} {j r : ℕ}

abbrev changeBase : Koszul.Complex R ⥤ Koszul.Complex A :=
  (ModuleCat.restrictScalars θ).mapHomologicalComplex (ComplexShape.up ℤ)

def weight (N : Koszul.Complex R) (z : R) : via θ N ⟶ via θ N :=
  (changeBase θ).map (z • 𝟙 N)

theorem weight_natural (z : R) (f : N ⟶ B) :
    weight θ N z ≫ (changeBase θ).map f = (changeBase θ).map f ≫ weight θ B z := by
  rw [weight,weight,← Functor.map_comp,← Functor.map_comp,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Category.comp_id]

def Pieces.via (P : Pieces N B j) : Pieces (FibreModel.via θ N) (FibreModel.via θ B) j where
  count := P.count
  project s := (changeBase θ).map (P.project s) ≫ ((changeBase θ).commShiftIso (j:ℤ)).hom.app N
  embed s := ((changeBase θ).commShiftIso (j:ℤ)).inv.app N ≫ (changeBase θ).map (P.embed s)
  split := by
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc,← Functor.map_comp,
      ← Functor.map_sum,P.split,CategoryTheory.Functor.map_id]

theorem via_exact {S : ShortComplex (Koszul.Complex R)} (h : S.ShortExact) :
    (S.map (changeBase θ)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact ((shortExact_iff_degreewise_shortExact S).mp h i).map_of_exact (ModuleCat.restrictScalars θ)

namespace Tower
variable (D : Tower N r)

def via : Tower (FibreModel.via θ N) r where
  J j := FibreModel.via θ (D.J j)
  Q j := FibreModel.via θ (D.Q j)
  inc j := (changeBase θ).map (D.inc j)
  proj j := (changeBase θ).map (D.proj j)
  zero j := by rw [← Functor.map_comp,D.zero,Functor.map_zero]
  exact j := via_exact θ (D.exact j)
  bottom := (changeBase θ).mapIso D.bottom
  ends i := (((ModuleCat.restrictScalars θ).map_isZero (D.ends i))).of_iso
    (viaHomology θ (D.J (r+1)) i)
  pieces j := (D.pieces j).via θ
  top := (changeBase θ).mapIso D.top ≪≫ ((changeBase θ).commShiftIso _).app N

theorem map_toBase (j : ℕ) :
    toBase (D.via θ).filtration j = (changeBase θ).map (toBase D.filtration j) := by
  induction j with
  | zero => rw [toBase,toBase,CategoryTheory.Functor.map_id]; rfl
  | succ n ih =>
    rw [toBase,toBase,ih,Functor.map_comp]
    rfl

theorem preserves (z : R) :
    (D.via θ).layers.Preserves (weight θ N z) (weight θ (D.J 0) z) := by
  refine ⟨weight θ (D.J r) z,?_,?_⟩
  · rw [map_toBase]
    exact (weight_natural θ z (toBase D.filtration r)).symm
  · let F := changeBase θ
    let E := (F.commShiftIso (r:ℤ)).hom.app N
    change weight θ (D.J r) z ≫ F.map (D.proj r) ≫ F.map D.top.hom ≫ E =
      F.map (D.proj r) ≫ (F.map D.top.hom ≫ E) ≫ (weight θ N z)⟦(r:ℤ)⟧'
    have he : weight θ (N⟦(r:ℤ)⟧) z ≫ E = E ≫ (weight θ N z)⟦(r:ℤ)⟧' := by
      have hh := (F.commShiftIso (r:ℤ)).hom.naturality (z • 𝟙 N)
      change F.map ((z • 𝟙 N)⟦(r:ℤ)⟧') ≫ E = E ≫ (weight θ N z)⟦(r:ℤ)⟧' at hh
      rw [Functor.map_smul,CategoryTheory.Functor.map_id] at hh
      exact hh
    rw [← Category.assoc,weight_natural,Category.assoc,← Category.assoc (weight θ (D.Q r) z),
      weight_natural,Category.assoc,he,Category.assoc]

end Tower
end
end Commuting.GlobalDual
