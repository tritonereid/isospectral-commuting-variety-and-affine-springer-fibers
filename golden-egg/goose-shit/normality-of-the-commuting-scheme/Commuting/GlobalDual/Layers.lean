import Commuting.GlobalDual.ExactLine
import Commuting.Filtration

/-! Restriction to the last nonzero layer of the Cartan filtration.
A direct sum decomposition is needed on the complexes, not just
on their underlying ungraded exterior modules. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex DerivedCategory
noncomputable section
universe u v
variable {A : Type u} [CommRing A] {N : Koszul.Complex A}
    (F : FlagFiltration N)

def toBase : ∀ j, F.J j ⟶ F.J 0
  | 0 => 𝟙 _
  | j+1 => F.inc j ≫ toBase j

structure Layers where
  below : ∀ j, j < F.rank →
    ∃ (m : ℕ) (p : Fin m → (F.Q j ⟶ N⟦(j:ℤ)⟧)) (a : Fin m → (N⟦(j:ℤ)⟧ ⟶ F.Q j)),
      ∑ s, p s ≫ a s = 𝟙 _
  top : F.Q F.rank ≅ N⟦(F.rank:ℤ)⟧

theorem top_projection : QuasiIso (F.proj F.rank) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (homologyMap (F.proj F.rank) i) :=
    ((F.exact F.rank).homology_exact₂ i).mono_g ((F.ends i).eq_of_src _ _)
  haveI : Epi (homologyMap (F.proj F.rank) i) :=
    ((F.exact F.rank).homology_exact₃ i (i+1) rfl).epi_f ((F.ends (i+1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)]

def LineBound (N : Koszul.Complex A) (c : ℕ) : Prop :=
  ∀ i : ℤ, i < -(c:ℤ) → Subsingleton (ToLine N i)

def preLine {W V : DerivedCategory (ModuleCat.{u} A)} (f : W ⟶ V) (i : ℤ) :
    (V ⟶ LineObj A i) →ₗ[A] (W ⟶ LineObj A i) where
  toFun z := f ≫ z
  map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
  map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _

def preLineIso {W V : DerivedCategory (ModuleCat.{u} A)} (f : W ≅ V) (i : ℤ) :
    (V ⟶ LineObj A i) ≃ₗ[A] (W ⟶ LineObj A i) where
  __ := preLine f.hom i
  invFun z := f.inv ≫ z
  left_inv _ := Iso.inv_hom_id_assoc _ _
  right_inv _ := Iso.hom_inv_id_assoc _ _

namespace Layers
variable {F} (L : Layers F) {c : ℕ} (h : LineBound N c)
    (i : ℤ) (hi : i ≤ -((c + F.rank : ℕ) : ℤ))

include L h hi in
theorem bijective (j : ℕ) (hj : j ≤ F.rank) :
    Function.Bijective (preLine (Q.map (toBase F j)) i) := by
  induction j with
  | zero =>
    rw [toBase,Q.map_id]
    exact ⟨fun x y e => by change 𝟙 _ ≫ x = 𝟙 _ ≫ y at e; simpa using e,
      fun x => ⟨x,Category.id_comp _⟩⟩
  | succ j ih =>
    obtain ⟨m,p,a,hs⟩ := L.below j hj
    have hf := ses_bijective (F.exact j) i
      (copies_zero p a hs (h ((j:ℤ)+i) (by omega)))
      (copies_zero p a hs (h ((j:ℤ)+(i-1)) (by omega)))
    rw [toBase,Q.map_comp]
    have he : ⇑(preLine (Q.map (F.inc j) ≫ Q.map (toBase F j)) i) =
        (preLine (Q.map (F.inc j)) i) ∘ (preLine (Q.map (toBase F j)) i) :=
      funext fun _ => Category.assoc _ _ _
    rw [he]
    exact hf.comp (ih (by omega))

def topIso : Q.obj (F.J F.rank) ≅ (Q.obj N)⟦(F.rank:ℤ)⟧ := by
  letI := top_projection F
  exact asIso (Q.map (F.proj F.rank)) ≪≫ Q.mapIso L.top ≪≫
    (Q.commShiftIso (F.rank:ℤ)).app N

def inclusion : (Q.obj N)⟦(F.rank:ℤ)⟧ ⟶ Q.obj (F.J 0) :=
  L.topIso.inv ≫ Q.map (toBase F F.rank)

def restrict (h : LineBound N c) (hi : i ≤ -((c + F.rank : ℕ) : ℤ)) :
    ToLine (F.J 0) i ≃ₗ[A] ((Q.obj N)⟦(F.rank:ℤ)⟧ ⟶ LineObj A i) :=
  (LinearEquiv.ofBijective _ (L.bijective h i hi F.rank le_rfl)).trans
    (preLineIso L.topIso.symm i)

theorem restrict_apply (f : ToLine (F.J 0) i) :
    L.restrict i h hi f = L.inclusion ≫ f := (Category.assoc _ _ _).symm

include L h in
theorem bound : LineBound (F.J 0) (c + F.rank) := by
  intro i hi
  have hs := shifted_zero (Q.obj N) (F.rank:ℤ)
    (h ((F.rank:ℤ)+i) (by omega)) (d := i) rfl
  exact (L.restrict i h hi.le).injective.subsingleton

end Layers
end
end Commuting.GlobalDual
