import Commuting.GlobalDual.Detector

/-! A self-adjoint action on a perfect complex. The two chain maps
obtained by pairing before or after the action need agree only up
to chain homotopy. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A k : Type u} [CommRing A] [CommRing k] {φ : A →+* k}
    {Y : Koszul.Complex A} {d : ℕ} (u : Y ⟶ Y)

def negAction (n : ℕ) : low Y n →ₗ[A] low Y n := (u.f _).hom

theorem negAction_comm (n : ℕ) (x : low Y (n+1)) :
    δ Y n (negAction u _ x) = negAction u _ (δ Y n x) :=
  ConcreteCategory.congr_hom (u.comm _ _) x

theorem closed_action {v : low Y d} (h : Closed φ Y d v) :
    Closed φ Y d (negAction u d v) := by
  intro f
  have he : Y.d _ (index d (-1)) (negAction u d v) =
      u.f _ (Y.d (-(d:ℤ)) (index d (-1)) v) :=
    ConcreteCategory.congr_hom (u.comm _ _) v
  rw [he]
  exact h (f.comp (u.f _).hom)

def act (z : Z Y 0) : Z Y 0 :=
  ⟨u.f 0 z.val,by
    have he := ConcreteCategory.congr_hom (u.comm 0 1) z.val
    change _ = u.f 1 (up Y 0 z.val) at he
    rw [z.property,map_zero] at he
    exact he⟩

def dualAction (d : ℕ) : dual Y d ⟶ dual Y d where
  f i := ModuleCat.ofHom (u.f (index d i)).hom.dualMap
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun f =>
    LinearMap.ext fun x =>
      congrArg (show Dual A (Y.X (index d i)) from f)
        (ConcreteCategory.congr_hom (u.comm (index d j) (index d i)) x).symm)

variable (φ : A →+* k) (P : Y ⟶ dual Y d)
def Balanced : Prop :=
  ∀ (z : Z Y 0) (v : low Y d), Closed φ Y d v →
    φ (bilinear P (act u z).val v) = φ (bilinear P z.val (negAction u d v))

theorem balanced_of_homotopy (h : Homotopy (u ≫ P) (P ≫ dualAction u d)) :
    Balanced u φ P := by
  intro z v hv
  have he := h.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at he
  have hx := ConcreteCategory.congr_hom he z.val
  let b : Dual A (Y.X (index d (-1))) := (h.hom 0 (-1)) z.val
  let l : pos Y 1 →ₗ[A] Dual A (low Y d) := (h.hom 1 0).hom
  change bilinear P (act u z).val =
    l (up Y 0 z.val) +
      (Y.d (-(d:ℤ)) (index d (-1))).hom.dualMap b +
      (negAction u d).dualMap (bilinear P z.val) at hx
  rw [z.property,map_zero,zero_add] at hx
  rw [hx,LinearMap.add_apply,map_add,LinearMap.dualMap_apply,hv b,zero_add]
  rfl

end
end Commuting.GlobalDual
