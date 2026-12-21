import Commuting.ShiftV2.Naturality
import Commuting.ShiftV2.Determinant
import Commuting.ShiftV2.Invariant
import Commuting.FormsV2.Simplex

/-! Signed local pairings for both flag complexes. Changes of frame on
vectors go from j to i, so forms and the target determinant go from i to j. -/
namespace Commuting.ShiftV2
open CategoryTheory Module LieAlgebra Flag Inner FormsV2 Exterior
noncomputable section
universe u
set_option maxHeartbeats 700000
section
variable (k V W : Type u) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]

abbrev detLine := LocalTerm k V (finrank k V)

def line : LocalTerm k (Dual k V) (finrank k V) ≃ₗ[k] detLine k W :=
  (normalized (finBasis k V).dualBasis).topLine.trans (normalized (finBasis k W)).topLine.symm

theorem line_natural (f : V →ₗ[k] V) (g : W →ₗ[k] W)
    (e : LinearMap.det f = LinearMap.det g) (v : LocalTerm k (Dual k V) (finrank k V)) :
    line k V W (restriction f.dualMap (finrank k V) v) =
      restriction g (finrank k W) (line k V W v) := by
  rw [top_action (finBasis k V).dualBasis,top_action (finBasis k W),det_dual,e,map_smul]

end
namespace Frame
variable {k L : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {q : ℕ} (p : P C q) (i j : Fin (q+1))
local notation "T" => L ⧸ C.up

def tangent : T →ₗ[k] T :=
  C.up.mapQ C.up ((Ad k L).act ((p.g j)⁻¹ * p.g i)).toLinearEquiv.toLinearMap
    (fun _ hx => C.maps_b (Ad k L) (p.same j i) hx)

theorem det_borel : LinearMap.det (p.borel i j) = LinearMap.det (tangent p i j) := by
  have h := det_sequence C.up ((Ad k L).act ((p.g j)⁻¹ * p.g i)).toLinearEquiv.toLinearMap
    (p.borel j i) (tangent p i j) (fun _ => rfl) (fun _ => rfl)
  rw [ad_det] at h
  change (1 : k) = LinearMap.det (p.borel j i) * LinearMap.det (tangent p i j) at h
  rw [← mul_one (LinearMap.det (p.borel i j)),h,← mul_assoc,
    ← LinearMap.det_comp (p.borel i j) (p.borel j i),
    p.borel_comp,p.borel_self,LinearMap.det_id,one_mul]

variable [IsAlgClosed k] [HasCentralRadical k L]

theorem det_nil : LinearMap.det (p.nil i j) = LinearMap.det (tangent p i j) := by
  let E := (LinearEquiv.prodComm k C.pos H).trans (C.split (pair H))
  have he (x) : E (x,0) = C.ofN x := by
    change C.split (pair H) (0,x) = _
    rw [C.split_apply,map_zero,zero_add]
  have h := det_split E (p.borel i j) (p.nil i j) LinearMap.id
    (fun x => by rw [he,he,p.borel_ofN]) (p.borel_project i j)
  rw [LinearMap.det_id,mul_one] at h
  exact h.symm.trans (det_borel p i j)

/-- The normal bundle has two copies of the tangent, so the relative
shift is n − 2n. Twisting by d (resp. 2n) gives the top Koszul degree. -/
theorem degrees (C : Chamber H) :
    let n : ℤ := finrank k (L ⧸ C.up)
    let d : ℤ := finrank k L
    d = 2*n + finrank k H ∧
    n - 2*n + d = finrank k C.b ∧ n - 2*n + 2*n = finrank k C.pos := by
  dsimp only
  rw [C.dim_g (pair H),C.dim_b (pair H),← C.dimensions (pair H)]
  omega

def db : Dual k (Dual k C.b) := Dual.eval k _ (C.ofN (p.bracket i))
def dn : Dual k (Dual k C.pos) := Dual.eval k _ (p.bracket i)

theorem compatB (x : Dual k C.b) : db p j ((p.borel i j).dualMap x) = db p i x :=
  congrArg x (p.borel_bracket i j)

theorem compatN (x : Dual k C.pos) : dn p j ((p.nil i j).dualMap x) = dn p i x :=
  congrArg x (p.nil_bracket i j)

def pairB : localK (db p i) ≅ dualInto (localK (db p i)) (finrank k C.b) (detLine k T) :=
  pairLine (finBasis k C.b).dualBasis _ (line k C.b T)

def pairN : localK (dn p i) ≅ dualInto (localK (dn p i)) (finrank k C.pos) (detLine k T) :=
  pairLine (finBasis k C.pos).dualBasis _ (line k C.pos T)

def detT : detLine k T →ₗ[k] detLine k T := (restriction (tangent p i j) (finrank k T)).hom

theorem pairB_natural :
    let F := localMap (p.borel i j).dualMap (compatB p i j)
    F ≫ (pairB p j).hom ≫ dualIntoMap F (finrank k C.b) LinearMap.id =
      (pairB p i).hom ≫ dualIntoMap (𝟙 _) _ (detT p i j) :=
  pairLine_natural _ _ _ (compatB p i j) _ _ _ (line_natural k _ _ _ _ (det_borel p i j))

theorem pairN_natural :
    let F := localMap (p.nil i j).dualMap (compatN p i j)
    F ≫ (pairN p j).hom ≫ dualIntoMap F (finrank k C.pos) LinearMap.id =
      (pairN p i).hom ≫ dualIntoMap (𝟙 _) _ (detT p i j) :=
  pairLine_natural _ _ _ (compatN p i j) _ _ _ (line_natural k _ _ _ _ (det_nil p i j))

end Frame
end
end Commuting.ShiftV2
