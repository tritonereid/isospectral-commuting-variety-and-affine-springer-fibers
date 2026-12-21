import Commuting.GlobalDual.Tower

/-! The finite sums of shifted complexes appearing in the associated
graded. Increasing tuples index an honest exterior basis, and there
is a unique such tuple at either endpoint. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {R : Type u} [CommRing R] (N : Koszul.Complex R)
    (I : Type)

def copies : Koszul.Complex R where
  X i := ModuleCat.of R (I → N.X i)
  d i j := ModuleCat.ofHom (LinearMap.pi fun t => (N.d i j).hom.comp (LinearMap.proj t))
  shape i j h := by
    rw [N.shape i j h]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  d_comp_d' i j k _ _ := by
    exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t =>
      ConcreteCategory.congr_hom (N.d_comp_d i j k) (x t))

namespace copies
variable {I}

def project (t : I) : copies N I ⟶ N where
  f _ := ModuleCat.ofHom (LinearMap.proj t)
  comm' _ _ _ := rfl

theorem ext {B : Koszul.Complex R} {f g : B ⟶ copies N I}
    (h : ∀ t, f ≫ project N t = g ≫ project N t) : f = g := by
  apply Hom.ext
  funext i
  exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t =>
    ConcreteCategory.congr_hom (congrArg (fun v => v.f i) (h t)) x)

open Classical
def embed (t : I) : N ⟶ copies N I where
  f i := ModuleCat.ofHom (LinearMap.single R (fun _ => N.X i) t)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    change N.d i j (Pi.single (M := fun _ => N.X i) t x s) = Pi.single (M := fun _ => N.X j) t (N.d i j x) s
    by_cases h : s = t
    · subst s
      rw [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem same (t : I) : embed N t ≫ project N t = 𝟙 _ := by
  apply Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Pi.single_eq_same (M := fun _ => N.X i) t x

theorem other {s t : I} (h : s ≠ t) : embed N t ≫ project N s = 0 := by
  apply Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Pi.single_eq_of_ne (M := fun _ => N.X i) h x

variable (I)
def singleton [Unique I] : copies N I ≅ N where
  hom := project N default
  inv := embed N default
  hom_inv_id := by
    apply ext
    intro t
    rw [Category.assoc,show t = default by exact Subsingleton.elim _ _,same,Category.id_comp,
      Category.comp_id]
  inv_hom_id := same _ _

theorem split [Fintype I] : ∑ t : I, project N t ≫ embed N t = 𝟙 _ := by
  apply ext
  intro s
  rw [Preadditive.sum_comp,Finset.sum_eq_single_of_mem s (Finset.mem_univ _),
    Category.assoc,same,Category.comp_id,Category.id_comp]
  intro t _ h
  rw [Category.assoc,other _ h.symm,Limits.comp_zero]

def pieces (j : ℕ) [Fintype I] : Pieces N (copies (N⟦(j:ℤ)⟧) I) j where
  count := Fintype.card I
  project s := project _ ((Fintype.equivFin I).symm s)
  embed s := embed _ ((Fintype.equivFin I).symm s)
  split := ((Fintype.equivFin I).symm.sum_comp (fun t => project _ t ≫ embed _ t)).trans
    (split _ I)

end copies

abbrev Indices (r j : ℕ) := Fin j ↪o Fin r

def emptyIndex (r : ℕ) : Unique (Indices r 0) where
  default := OrderEmbedding.ofStrictMono Fin.elim0 (by intro i; exact Fin.elim0 i)
  uniq _ := RelEmbedding.ext fun i => Fin.elim0 i

def fullIndex (r : ℕ) : Unique (Indices r r) where
  default := RelEmbedding.refl _
  uniq f := by
    have h (g : Indices r r) : (g : Fin r → Fin r) =
        Finset.univ.orderEmbOfFin (Fintype.card_fin r) :=
      Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) g.strictMono
    exact RelEmbedding.ext (congrFun ((h f).trans (h (RelEmbedding.refl _)).symm))

theorem noIndices {r j : ℕ} (h : r < j) (s : Indices r j) : False := by
  have he := Fintype.card_le_of_injective _ s.injective
  rw [Fintype.card_fin,Fintype.card_fin] at he
  omega

end
end Commuting.GlobalDual
