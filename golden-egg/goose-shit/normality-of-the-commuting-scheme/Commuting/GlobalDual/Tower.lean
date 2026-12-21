import Commuting.GlobalDual.Layers

/-! A filtration whose layers are given explicitly by finite
families of shifted summands, as furnished by the exterior-power
calculation in a Cartan basis. Such data yield both of the
filtration comparisons. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {A : Type u} [CommRing A] {N B : Koszul.Complex A} {j : ℕ}

structure Pieces (N B : Koszul.Complex A) (j : ℕ) where
  count : ℕ
  project : Fin count → (B ⟶ N⟦(j:ℤ)⟧)
  embed : Fin count → (N⟦(j:ℤ)⟧ ⟶ B)
  split : ∑ s, project s ≫ embed s = 𝟙 _

namespace Pieces
variable (P : Pieces N B j)

def singleton (e : B ≅ N⟦(j:ℤ)⟧) : Pieces N B j where
  count := 1
  project _ := e.hom
  embed _ := e.inv
  split := by simp

def shift (i : ℤ) : (N⟦(j:ℤ)⟧).homology i ≅ N.homology (i+j) :=
  (CochainComplex.ShiftSequence.shiftIso _ (j:ℤ) i (i+j) (by omega)).app N

def coord (i : ℤ) (s : Fin P.count) : B.homology i ⟶ N.homology (i+j) :=
  homologyMap (P.project s) i ≫ (shift (N := N) (j := j) i).hom

theorem detect (i : ℤ) {V : ModuleCat.{u} A} (f : V ⟶ B.homology i)
    (h : ∀ s, f ≫ P.coord i s = 0) : f = 0 := by
  let H := homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i
  have he : f ≫ H.map (𝟙 B) = 0 := by
    rw [← P.split,H.map_sum,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro s _
    have hx : f ≫ H.map (P.project s) = 0 := by
      apply (cancel_mono (shift (N := N) (j := j) i).hom).mp
      rw [Category.assoc,Limits.zero_comp]
      exact h s
    rw [H.map_comp,← Category.assoc,hx,Limits.zero_comp]
  rw [H.map_id] at he
  exact (Category.comp_id f).symm.trans he

end Pieces

structure Tower (N : Koszul.Complex A) (r : ℕ) where
  J : ℕ → Koszul.Complex A
  Q : ℕ → Koszul.Complex A
  inc : ∀ j, J (j+1) ⟶ J j
  proj : ∀ j, J j ⟶ Q j
  zero : ∀ j, inc j ≫ proj j = 0
  exact : ∀ j, (ShortComplex.mk _ _ (zero j)).ShortExact
  bottom : Q 0 ≅ N
  ends : ∀ i, Limits.IsZero ((J (r+1)).homology i)
  pieces : ∀ j, Pieces N (Q j) j
  top : Q r ≅ N⟦(r:ℤ)⟧

namespace Tower
variable {r : ℕ} (D : Tower N r)

def filtration : FlagFiltration N where
  J := D.J
  Q := D.Q
  inc := D.inc
  proj := D.proj
  zero := D.zero
  exact := D.exact
  bottom := D.bottom
  rank := r
  ends := D.ends
  count j := (D.pieces j).count
  coord j := (D.pieces j).coord
  detect j := (D.pieces j).detect

def layers : Layers D.filtration where
  below j _ := ⟨_, (D.pieces j).project,(D.pieces j).embed,(D.pieces j).split⟩
  top := D.top

end Tower
end
end Commuting.GlobalDual
