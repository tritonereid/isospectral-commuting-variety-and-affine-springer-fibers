import Commuting.GlobalDual.Single

/-! Vanishing of a dual cohomology group is equivalent to the
absence of derived morphisms to a shifted copy of the base ring. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module DerivedCategory
noncomputable section
universe u v
variable {A : Type u} [CommRing A] {X : Koszul.Complex A} {d : ℕ} {i : ℤ}

abbrev Cycle (X : Koszul.Complex A) (d : ℕ) (i : ℤ) :=
  LinearMap.ker ((dual X d).d i (i+1)).hom

def lineMap (z : Cycle X d i) : X ⟶ lineComplex A (index d i) :=
  mkHomToSingle (ModuleCat.ofHom (show Dual A (X.X (index d i)) from z.val)) (by
    intro j hj
    obtain rfl : j = index d (i+1) := by simp [index_eq] at hj ⊢; omega
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact DFunLike.congr_fun (show (X.d (index d (i+1)) (index d i)).hom.dualMap
      (show Dual A (X.X (index d i)) from z.val) = 0 from z.property) x)

theorem lineMap_value (z : Cycle X d i) :
    valueAt (lineMap z) = (show Dual A (X.X (index d i)) from z.val) := by
  rw [valueAt,lineMap,mkHomToSingle_f,Category.assoc,lineIso,Iso.inv_hom_id,Category.comp_id]
  rfl

def asCycle (d : ℕ) (i : ℤ) (f : X ⟶ lineComplex A (index d i)) : Cycle X d i :=
  ⟨valueAt f,LinearMap.ext fun x => valueAt_zero f _ x⟩

theorem lineMap_asCycle (f : X ⟶ lineComplex A (index d i)) : lineMap (asCycle d i f) = f :=
  valueAt_ext (lineMap_value _)

theorem lineMap_add (x y : Cycle X d i) : lineMap (x+y) = lineMap x + lineMap y := by
  apply valueAt_ext
  rw [lineMap_value,show valueAt (lineMap x + lineMap y) = valueAt (lineMap x) + valueAt (lineMap y)
    by rw [valueAt,valueAt,valueAt,add_f_apply,Preadditive.add_comp]; rfl,
      lineMap_value,lineMap_value]
  rfl

theorem lineMap_smul (a : A) (x : Cycle X d i) : lineMap (a • x) = a • lineMap x := by
  apply valueAt_ext
  rw [lineMap_value,show valueAt (a • lineMap x) = a • valueAt (lineMap x)
    by rw [valueAt,valueAt,smul_f_apply,Linear.smul_comp]; rfl,lineMap_value]
  rfl

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)] (hp : KProj X)

include hp in
theorem lineMap_zero_iff (z : Cycle X d i) :
    Q.map (lineMap z) = 0 ↔ z.val ∈ LinearMap.range ((dual X d).d (i-1) i).hom := by
  rw [derived_zero_iff hp _ (show index d i + 1 = index d (i-1) by simp [index_eq]; omega),
    lineMap_value]
  exact ⟨fun ⟨c,hc⟩ => ⟨c,hc.symm⟩,fun ⟨c,hc⟩ => ⟨c,hc.symm⟩⟩

include hp in
theorem dual_vanish_iff (d : ℕ) (i : ℤ) :
    Limits.IsZero ((dual X d).homology i) ↔
      Subsingleton (Q.obj X ⟶ Q.obj (lineComplex A (index d i))) := by
  rw [← (dual X d).exactAt_iff_isZero_homology,
    exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h
    have hv (f : Q.obj X ⟶ Q.obj (lineComplex A (index d i))) : f = 0 := by
      obtain ⟨f,rfl⟩ := hp.represent f
      rw [← lineMap_asCycle f,lineMap_zero_iff hp]
      exact h _ (asCycle d i f).property
    exact ⟨fun a b => (hv a).trans (hv b).symm⟩
  · intro h x hx
    exact (lineMap_zero_iff hp (show Cycle X d i from ⟨x,hx⟩)).mp (h.elim _ _)

end
end Commuting.GlobalDual
