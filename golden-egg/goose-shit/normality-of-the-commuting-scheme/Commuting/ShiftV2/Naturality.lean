import Commuting.ShiftV2.Relative

/-! Naturality on changes of frames. The determinant transforms by the
top exterior power. In particular the local maps glue independently of
the temporary bases used for the perfect-pairing argument. -/
namespace Commuting.ShiftV2
open CategoryTheory HomologicalComplex Module Exterior GlobalDual
noncomputable section
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {m : ℕ}

def dualIntoMap {X Y : Koszul.Complex R} (q : X ⟶ Y) (d : ℕ) (a : M →ₗ[R] N) :
    dualInto Y d M ⟶ dualInto X d N where
  f i := ModuleCat.ofHom {
    toFun := fun l => a.comp (l.comp (q.f (index d i)).hom)
    map_add' := fun _ _ => LinearMap.ext fun _ => map_add a _ _
    map_smul' := fun _ _ => LinearMap.ext fun _ => map_smul a _ _ }
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun l => LinearMap.ext fun x =>
    congrArg (a.comp (show Y.X (index d i) →ₗ[R] M from l))
      (ConcreteCategory.congr_hom (q.comm (index d j) (index d i)) x).symm)

variable (B : Basis (Fin m) R M) (C : Basis (Fin m) R N)
    {f : Dual R M} {g : Dual R N} (u : M →ₗ[R] N) (h : ∀ x, g (u x) = f x)

def localMap (h : ∀ x, g (u x) = f x) : localK f ⟶ localK g :=
  extendMap (chainMap f u g h) ComplexShape.embeddingDownNat

theorem localMap_insert (n : ℕ) (x : LocalTerm R M n) :
    (localMap u h).f (-(n:ℤ)) (insertLocal f n x) =
      insertLocal g n (restriction u n x) := by
  have he : (localIso f n).inv ≫ (localMap u h).f (-(n:ℤ)) =
      restriction u n ≫ (localIso g n).inv := by
    rw [localMap,extendMap_f _ _ (i := n) (by simp)]
    exact Iso.inv_hom_id_assoc _ _
  exact ConcreteCategory.congr_hom he x

private theorem detEntry_natural (i j : ℤ) (hij : i+j = -(m:ℤ))
    (x : (localK f).X i) (y : (localK f).X j) :
    detEntry C g i j hij ((localMap u h).f i x) ((localMap u h).f j y) =
      restriction u m (detEntry B f i j hij x y) := by
  by_cases hi : -(m:ℤ) ≤ i ∧ i ≤ 0
  · obtain ⟨a,rfl⟩ : ∃ a : ℕ, i = -(a:ℤ) := ⟨(-i).toNat,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, j = -(b:ℤ) := ⟨(-j).toNat,by omega⟩
    obtain ⟨v,rfl⟩ := (localIso f a).toLinearEquiv.symm.surjective x
    obtain ⟨w,rfl⟩ := (localIso f b).toLinearEquiv.symm.surjective y
    change detEntry C g _ _ _ ((localMap u h).f _ (insertLocal f a v))
        ((localMap u h).f _ (insertLocal f b w)) =
      restriction u m (detEntry B f _ _ _ (insertLocal f a v) (insertLocal f b w))
    rw [localMap_insert,localMap_insert]
    apply Subtype.ext
    change _ = ExteriorAlgebra.map u (detEntry B f _ _ _ (insertLocal f a v) (insertLocal f b w)).val
    rw [pairDet_apply _ _ _ _ (by omega),pairDet_apply _ _ _ _ (by omega),map_smul,map_mul]
    rfl
  haveI := outside B f i hi
  rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero,map_zero,
    LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem pairDet_natural :
    localMap u h ≫ (pairDet C g).hom ≫ dualIntoMap (localMap u h) m LinearMap.id =
      (pairDet B f).hom ≫ dualIntoMap (𝟙 (localK f)) m (restriction u m).hom :=
  Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.ext fun y =>
    detEntry_natural B C u h i (index m i) (by rw [index_eq]; omega) x y))


def relabel (X : Koszul.Complex R) (d : ℕ) (e : M ≃ₗ[R] N) :
    dualInto X d M ≅ dualInto X d N where
  hom := dualIntoMap (𝟙 X) d e.toLinearMap
  inv := dualIntoMap (𝟙 X) d e.symm.toLinearMap
  hom_inv_id := Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun l =>
    LinearMap.ext fun x => e.symm_apply_apply ((show X.X (index d i) →ₗ[R] M from l) x)))
  inv_hom_id := Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun l =>
    LinearMap.ext fun x => e.apply_symm_apply ((show X.X (index d i) →ₗ[R] N from l) x)))

variable {T : Type u} [AddCommGroup T] [Module R T]

def pairLine (f : Dual R M) (t : LocalTerm R M m ≃ₗ[R] T) :
    localK f ≅ dualInto (localK f) m T :=
  pairDet B f ≪≫ relabel _ _ t

theorem pairLine_natural (s : LocalTerm R M m ≃ₗ[R] T) (t : LocalTerm R N m ≃ₗ[R] T)
    (a : T →ₗ[R] T) (ha : ∀ v, t (restriction u m v) = a (s v)) :
    localMap u h ≫ (pairLine C g t).hom ≫ dualIntoMap (localMap u h) m LinearMap.id =
      (pairLine B f s).hom ≫ dualIntoMap (𝟙 (localK f)) m a :=
  Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.ext fun y =>
    (congrArg t (detEntry_natural B C u h i (index m i) (by rw [index_eq]; omega) x y)).trans
      (ha _)))

end
end Commuting.ShiftV2
