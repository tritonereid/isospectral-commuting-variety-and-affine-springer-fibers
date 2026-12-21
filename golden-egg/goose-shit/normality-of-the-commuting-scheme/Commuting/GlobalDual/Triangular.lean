import Commuting.GlobalDual.Copies

/-! Construct the filtration from triangular coordinate changes.
A splitting of the terms is sufficient. A splitting of the complex,
or even of a single exact sequence of complexes, is not used. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {R : Type u} [CommRing R]

abbrev Blocks (N : Koszul.Complex R) (r : ℕ) (i : ℤ) :=
  ∀ j : ℕ, Indices r j → (N⟦(j:ℤ)⟧).X i

def AtLeast {N : Koszul.Complex R} {r : ℕ} {i : ℤ}
    (x : Blocks N r i) (j : ℕ) : Prop := ∀ m, m < j → x m = 0

structure Triangular (N B : Koszul.Complex R) (r : ℕ) where
  coord : ∀ i, B.X i ≃ₗ[R] Blocks N r i
  leading : ∀ (i l : ℤ) (j : ℕ), i + 1 = l → ∀ x, AtLeast (coord i x) j →
    ∀ s, coord l (B.d i l x) j s = (N⟦(j:ℤ)⟧).d i l (coord i x j s)

namespace Triangular
variable {N B : Koszul.Complex R} {r : ℕ} (T : Triangular N B r)

def pow (j : ℕ) (i : ℤ) : Submodule R (B.X i) where
  carrier := {x | AtLeast (T.coord i x) j}
  zero_mem' m _ := by rw [map_zero]; rfl
  add_mem' hx hy m hm := by
    rw [map_add,Pi.add_apply,hx _ hm,hy _ hm,add_zero]
  smul_mem' a _ hx m hm := by
    rw [map_smul,Pi.smul_apply,hx _ hm,smul_zero]

theorem diff_mem (j : ℕ) (i l : ℤ) {x} (hx : x ∈ T.pow j i) :
    B.d i l x ∈ T.pow j l := by
  by_cases h : (ComplexShape.up ℤ).Rel i l
  · intro m hm
    funext s
    rw [T.leading i l m h x (fun n hn => hx n (hn.trans hm)),hx m hm,Pi.zero_apply,
      map_zero,Pi.zero_apply]
  rw [B.shape _ _ h]
  exact (T.pow _ _).zero_mem

def J (j : ℕ) : Koszul.Complex R where
  X i := ModuleCat.of R (T.pow j i)
  d i l := ModuleCat.ofHom (((B.d i l).hom.comp (T.pow j i).subtype).codRestrict _
    (fun x => T.diff_mem _ _ _ x.property))
  shape i l h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom (B.shape i l h) x.val))
  d_comp_d' i l k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom (B.d_comp_d i l k) x.val))

def whole : B ≅ T.J 0 where
  hom := {
    f i := ModuleCat.ofHom (LinearMap.id.codRestrict (T.pow 0 i)
      (fun _ _ h => False.elim (Nat.not_lt_zero _ h)))
    comm' _ _ _ := rfl }
  inv := {
    f i := ModuleCat.ofHom (T.pow 0 i).subtype
    comm' _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem decreasing (j : ℕ) (i : ℤ) : T.pow (j+1) i ≤ T.pow j i :=
  fun _ hx m hm => hx m (Nat.lt_succ_of_lt hm)

def inc (j : ℕ) : T.J (j+1) ⟶ T.J j where
  f i := ModuleCat.ofHom (Submodule.inclusion (T.decreasing j i))
  comm' _ _ _ := rfl

abbrev Q (N : Koszul.Complex R) (r j : ℕ) := copies (N⟦(j:ℤ)⟧) (Indices r j)

def proj (j : ℕ) : T.J j ⟶ Q N r j where
  f i := ModuleCat.ofHom ((LinearMap.proj j).comp
    ((T.coord i).toLinearMap.comp (T.pow j i).subtype))
  comm' i l h := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s =>
    (T.leading i l j h x.val x.property s).symm)

theorem zero (j : ℕ) : T.inc j ≫ T.proj j = 0 := by
  apply Hom.ext
  funext i
  exact ModuleCat.hom_ext (LinearMap.ext fun x => x.property j (Nat.lt_succ_self _))

theorem onto (j : ℕ) (i : ℤ) : Function.Surjective ((T.proj j).f i) := by
  intro y
  let z : Blocks N r i := Pi.single (M := fun m =>
    Indices r m → (N⟦(m:ℤ)⟧).X i) j y
  let x := (T.coord i).symm z
  have he : T.coord i x = z := (T.coord i).apply_symm_apply _
  have hx : x ∈ T.pow j i := by
    intro m hm
    rw [he]
    exact Pi.single_eq_of_ne hm.ne _
  refine ⟨⟨x,hx⟩,?_⟩
  change T.coord i x j = _
  rw [he]
  exact Pi.single_eq_same j _

theorem short (j : ℕ) : (ShortComplex.mk _ _ (T.zero j)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have he : x.val ∈ T.pow (j+1) i := by
      intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
      · exact x.property m h
      exact hx
    exact ⟨⟨x.val,he⟩,rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (T.decreasing j i))
  · exact (ModuleCat.epi_iff_surjective _).mpr (T.onto j i)

theorem ends (i : ℤ) : Limits.IsZero ((T.J (r+1)).homology i) := by
  apply ((T.J (r+1)).sc i).isZero_homology_of_isZero_X₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => Subtype.ext ((T.coord i).injective ?_)⟩
  funext m
  by_cases h : m < r+1
  · rw [x.property m h,y.property m h]
  exact funext fun s => False.elim (noIndices (by omega : r < m) s)

def tower : Tower N r where
  J := T.J
  Q := Q N r
  inc := T.inc
  proj := T.proj
  zero := T.zero
  exact := T.short
  bottom := by
    letI := emptyIndex r
    exact copies.singleton _ _ ≪≫ (shiftFunctorZero (Koszul.Complex R) ℤ).app N
  ends := T.ends
  pieces := fun j => copies.pieces N (Indices r j) j
  top := by
    letI := fullIndex r
    exact copies.singleton _ _

end Triangular
end
end Commuting.GlobalDual
