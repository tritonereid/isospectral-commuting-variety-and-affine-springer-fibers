import Commuting.GlobalDual.Naturality

/-! The dual complex as a contravariant functor, and the action on
degree-zero cohomology. We shall use this cohomology directly, so
that no self-duality of the Borel complex is needed. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A : Type u} [CommRing A] {X Y B : Koszul.Complex A}

abbrev Dzero (Y : Koszul.Complex A) (d : ℕ) := ↥((dual Y d).homology 0)

def pullMap (f : X ⟶ Y) (d : ℕ) : dual Y d ⟶ dual X d where
  f i := ModuleCat.ofHom (f.f (index d i)).hom.dualMap
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun l =>
    LinearMap.ext fun x =>
      congrArg (show Dual A (Y.X (index d i)) from l)
        (ConcreteCategory.congr_hom (f.comm (index d j) (index d i)) x).symm)

def pull (f : X ⟶ Y) (d : ℕ) : Dzero Y d →ₗ[A] Dzero X d :=
  (homologyMap (pullMap f d) 0).hom

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ B) (d : ℕ) (z : Dzero B d) :
    pull (f ≫ g) d z = pull f d (pull g d z) := by
  have he : pullMap (f ≫ g) d = pullMap g d ≫ pullMap f d :=
    HomologicalComplex.Hom.ext (funext fun _ => rfl)
  rw [pull,he,homologyMap_comp]
  rfl

theorem pull_add (f g : X ⟶ Y) (d : ℕ) (z : Dzero Y d) :
    pull (f + g) d z = pull f d z + pull g d z := by
  have he : pullMap (f + g) d = pullMap f d + pullMap g d := by
    refine HomologicalComplex.Hom.ext (funext fun i => ModuleCat.hom_ext ?_)
    refine LinearMap.ext fun l => LinearMap.ext fun x => ?_
    exact map_add (show Dual A (Y.X (index d i)) from l) _ _
  rw [pull,he,homologyMap_add]
  rfl

theorem pull_smul_id (a : A) (d : ℕ) (z : Dzero Y d) :
    pull (a • 𝟙 Y) d z = a • z := by
  obtain ⟨x,rfl⟩ := classMap_surj (dual Y d) z
  change homologyMap (pullMap _ _) 0 (classMap _ _) = _
  rw [← class_act,← map_smul]
  apply congrArg (classMap _)
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  exact map_smul (show Dual A (low Y d) from x.val) _ _

theorem pull_self (f : Y ⟶ Y) (d : ℕ) (x : Z (dual Y d) 0) :
    pull f d (classMap _ x) = classMap _ (act (dualAction f d) x) :=
  (class_act _ _).symm

theorem positive_dual (h : Perfect Y) (d : ℕ)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero ((dual Y d).homology i)) :
    Positive (dual Y d) where
  bounded := by
    obtain ⟨m,hm⟩ := h.bounded
    refine ⟨m,fun n hn => ?_⟩
    haveI := hm (index d n) (by rw [index_eq]; omega)
    change Subsingleton (Dual A (Y.X (index d n)))
    infer_instance
  projective n := by
    letI := h.finite (index d n)
    letI := h.projective (index d n)
    exact Module.dual_projective (R := A) (M := Y.X (index d n))
  vanish := van

end
end Commuting.GlobalDual
