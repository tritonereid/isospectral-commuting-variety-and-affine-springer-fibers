import Commuting.GlobalDual.Classes

/-!
Dual of a finite projective cochain complex with target A[d].
The signs are absorbed into the maps of the pairing, so the
differential of a functional is precomposition with the differential.
-/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A : Type u} [CommRing A] (Y : Koszul.Complex A)

abbrev low (n : ℕ) := ↥(Y.X (-(n:ℤ)))
def δ (n : ℕ) : low Y (n+1) →ₗ[A] low Y n := (Y.d _ _).hom

theorem δδ (n : ℕ) (x : low Y (n+2)) : δ Y n (δ Y (n+1) x) = 0 :=
  ConcreteCategory.congr_hom (Y.d_comp_d _ _ _) x

def index (d : ℕ) : ℤ → ℤ
  | .ofNat n => -↑(d + n)
  | .negSucc n => -↑d + ↑(n+1)

theorem index_eq (d : ℕ) (i : ℤ) : index d i = -↑d - i := by
  cases i <;> simp [index] <;> omega

def dual (d : ℕ) : Koszul.Complex A where
  X i := ModuleCat.of A (Dual A (Y.X (index d i)))
  d i j := ModuleCat.ofHom (Y.d (index d j) (index d i)).hom.dualMap
  shape i j h := by
    have he : ¬ (ComplexShape.up ℤ).Rel (index d j) (index d i) := by
      simp [index_eq] at h ⊢
      omega
    rw [Y.shape _ _ he]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => map_zero f)
  d_comp_d' i j k _ _ :=
    ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
      change f (Y.d _ _ (Y.d _ _ x)) = 0
      rw [show Y.d _ _ (Y.d _ _ x) = 0 from
        ConcreteCategory.congr_hom (Y.d_comp_d (index d k) (index d j) (index d i)) x,map_zero])

/-- Only a lower bound on the complex is needed here. -/
structure Perfect : Prop where
  finite : ∀ i, Module.Finite A (Y.X i)
  projective : ∀ i, Module.Projective A (Y.X i)
  bounded : ∃ m : ℕ, ∀ i : ℤ, i ≤ -(m:ℤ) → Subsingleton (Y.X i)

variable {Y} {d : ℕ} (P : Y ⟶ dual Y d)

theorem dual_positive [QuasiIso P] (h : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i)) : Positive (dual Y d) where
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
  vanish i hi := (van i hi).of_iso (isoOfQuasiIsoAt P i).symm

def bilinear : pos Y 0 →ₗ[A] Dual A (low Y d) := (P.f 0).hom

theorem bilinear_cycle (x : Z Y 0) (b : low Y (d+1)) :
    bilinear P x.val (δ Y d b) = 0 := by
  have hz : up (dual Y d) 0 (P.f 0 x.val) = 0 := by
    have hc := (ConcreteCategory.congr_hom (P.comm 0 1) x.val)
    change _ = P.f 1 (up Y 0 x.val) at hc
    rw [x.property,map_zero] at hc
    exact hc
  exact DFunLike.congr_fun (show (δ Y d).dualMap (bilinear P x.val) = 0 from hz) b

def coeval (i : ℤ) : Y.X i →ₗ[A] Dual A (Y.X (index d i)) := (P.f i).hom

theorem bilinear_boundary (c : neg Y 1) (v : low Y d) :
    bilinear P (down Y 0 c) v = coeval P (-1) c
      (Y.d (-(d:ℤ)) (index d (-1)) v) := by
  have eq : bilinear P (down Y 0 c) =
      (Y.d (index d 0) (index d (-1))).hom.dualMap (coeval P (-1) c) :=
    (ConcreteCategory.congr_hom (P.comm (-1) 0) c).symm
  exact DFunLike.congr_fun eq v

end
end Commuting.GlobalDual
