import Commuting.GlobalDual.BracketModel

/-! Passing fibre evaluations to projective replacements. Closedness
is expressed using ordinary A-linear functionals, while the geometric
evaluation can take values in any vector space over the residue field. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
section
variable {A k W : Type u} [CommRing A] [Field k]
    [AddCommGroup W] [Module k W] {X Y : Koszul.Complex A}
    {φ : A →+* k} {n : ℕ} {v : low X n}

theorem closed_map (f : X ⟶ Y) (hv : Closed φ X n v) :
    Closed φ Y n (f.f _ v) := by
  intro l
  have he : Y.d _ (index n (-1)) (f.f _ v) =
      f.f _ (X.d (-(n:ℤ)) (index n (-1)) v) := ConcreteCategory.congr_hom (f.comm _ _) v
  rw [he]
  exact hv (l.comp (f.f _).hom)

theorem closed_semilinear [Module.Projective A (X.X (index n (-1)))]
    (hs : Function.Surjective φ) (hv : Closed φ X n v)
    (g : X.X (index n (-1)) →ₛₗ[φ] W) :
    g (X.d (-(n:ℤ)) (index n (-1)) v) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨u,hu⟩ := lift_semilinear (l.comp g) (RingHom.id A) φ (fun _ => rfl) hs
  exact (hu _).symm.trans (hv u)

theorem fibre_homotopy [Module.Projective A (X.X (index n (-1)))]
    (hs : Function.Surjective φ) {f g : X ⟶ Y} (h : Homotopy f g)
    (l : low Y n →ₛₗ[φ] W) (hl : ∀ y, l (δ Y n y) = 0) (hv : Closed φ X n v) :
    l (f.f _ v) = l (g.f _ v) := by
  have he := h.comm (-(n:ℤ))
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-(n:ℤ)) (index n (-1)) by simp [index_eq]),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-↑(n+1)) (-(n:ℤ)) by simp)] at he
  have hx : f.f _ v =
      h.hom _ _ (X.d (-(n:ℤ)) (index n (-1)) v) +
        δ Y n (h.hom _ _ v) + g.f _ v :=
    ConcreteCategory.congr_hom he v
  rw [hx,map_add,map_add,hl,add_zero]
  have hz := closed_semilinear hs hv (l.comp (h.hom (index n (-1)) (-(n:ℤ))).hom)
  rw [LinearMap.comp_apply] at hz
  rw [hz,zero_add]

end

variable {k L ι V : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    {e : Basis ι k L} {Y B : Koszul.Complex (Ambient ι k)}
    [AddCommGroup V] [Module k V] {j : V →ₗ[k] L}
    {φ : Ambient ι k →+* k} {n : ℕ} {r : Kg e ⟶ B} {f : Kg e ⟶ Y} {y : Y ⟶ B}
    (hs : Function.Surjective φ) (hφ : bracketIdeal e ≤ RingHom.ker φ)
    (h : Homotopy (f ≫ y) r)
    (q : Evaluation (asRestriction r) φ j n)

namespace Evaluation

def replace : Evaluation (asRestriction f) φ j n where
  out := q.out.comp (y.f _).hom
  kills z := by
    have he : δ B n (y.f _ z) = y.f _ (δ Y n z) := ConcreteCategory.congr_hom (y.comm _ _) z
    change q.out (y.f _ (δ Y n z)) = 0
    rw [← he,q.kills]
  natural α := by
    letI := kg_projective e (index n (-1))
    have hc : Closed φ (Kg e) n (wedgeIn e n (ordered e α)) :=
      (asRestriction (𝟙 (Kg e))).ordered_closed φ hφ α
    exact (fibre_homotopy hs h q.out q.kills hc).trans (q.natural α)

theorem replace_eigen (hp : Perfect Y) {u : Y ⟶ Y} {v : B ⟶ B}
    (hu : Homotopy (u ≫ y) (y ≫ v)) {a : k} (hv : q.Eigen v a) :
    (replace hs hφ h q).Eigen u a := by
  letI := hp.projective (index n (-1))
  intro w hw
  exact (fibre_homotopy hs hu q.out q.kills hw).trans (hv _ (closed_map y hw))

end Evaluation
end
end Commuting.GlobalDual
