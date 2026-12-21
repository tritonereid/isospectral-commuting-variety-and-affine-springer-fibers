import Commuting.V2.Internal

/-! Wedge multiplication gives the global identification with the
sheaf Hom, including the frame transformations and signs. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2
noncomputable section
universe u
variable {k R M Z : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]
  [AddCommGroup Z] [Module k Z] {m : ℕ}
set_option maxHeartbeats 650000

variable {S : Nerve k R} (B : Bundle S M) (L : Twist B Z) (O : Orientation k M Z m)

namespace Orientation
def row (q : ℕ) : S.A M q →ₗ[R] S.HomRow M Z q where
  toFun x p := O.pair (x p)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := funext fun p => map_smul O.pair (S.base q a p) (x p)

def all : B.double.All →ₗ[R] S.Rows M Z :=
  LinearMap.pi fun q => (O.row q).comp (LinearMap.proj q)

def forms (i : ℤ) : B.total.X i ≃ₗ[R] S.HomTerm M Z m i :=
  LinearEquiv.ofBijective ((O.all B).comp (B.double.part i).subtype |>.codRestrict (S.HomTerm M Z m i)
    (fun x q => ⟨fun ℓ => (x.property q).1 (ℓ.comp O.pair.toLinearMap),
      fun p => (O.supported _ _).mpr ((x.property q).2 p)⟩)) (by
    constructor
    · intro x y h
      exact Subtype.ext (funext fun q => funext fun p => O.pair.injective
        (congrArg (fun z : ↥(S.HomTerm M Z m i) => z.val q p) h))
    intro y
    refine ⟨⟨fun q p => O.pair.symm (y.val q p),fun q => ⟨?_,?_⟩⟩,?_⟩
    · exact fun ℓ => (y.property q).1 (ℓ.comp O.pair.symm.toLinearMap)
    · intro p
      apply (O.supported _ _).mp
      rw [LinearEquiv.apply_symm_apply]
      exact (y.property q).2 p
    exact Subtype.ext (funext fun q => funext fun p => O.pair.apply_symm_apply (y.val q p)))

def Compatible : Prop := ∀ {q} (a : Fin (q+2)) (p : S.P (q+1)) (w : ⋀[k]^m M),
  O.line (restriction (B.f a p) m w) = L.line a p (O.line w)

variable {B L O} (h : Compatible B L O)
include h

theorem readFace {q : ℕ} (a : Fin (q+2)) (x : S.A M q) :
    O.row (q+1) (B.face a x) = Twist.face B L a (O.row q x) := by
  funext p
  apply LinearMap.ext
  intro y
  have H := O.transport (B.f a p) (L.line a p) (h a p) (x (S.drop a p))
    (ExteriorAlgebra.map (L.back a p) y)
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,L.rev,ExteriorAlgebra.map_id] at H
  exact H

theorem readHorizontal (x : B.double.All) :
    O.all B (B.double.H x) = Twist.horizontal B L (O.all B x) := by
  funext q
  cases q with
  | zero => exact map_zero (O.row 0)
  | succ q =>
    change O.row _ (B.double.alt q (x q)) = ∑ a : Fin (q+2),
      (-1:R) ^ (a:ℕ) • Twist.face B L a (O.row q (x q))
    rw [B.double.alt_apply,map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul]
      exact congrArg ((-1:R) ^ (a:ℕ) • ·) (readFace h a (x q))

def relative (h : Compatible B L O) : RelativeHom B L m where
  d i := (O.forms B (i+1)).toLinearMap.comp
    ((B.double.diff i).hom.comp (O.forms B i).symm.toLinearMap)
  rule i x := by
    obtain ⟨y,rfl⟩ := (O.forms B i).surjective x
    change (O.forms B (i+1) ((B.double.diff i).hom ((O.forms B i).symm (O.forms B i y)))).val = _
    rw [LinearEquiv.symm_apply_apply]
    change O.all B (B.double.V y.val + (i.negOnePow : ℤ) • B.double.H y.val) =
      Twist.vertical B i (O.all B y.val) + (i.negOnePow : ℤ) • Twist.horizontal B L (O.all B y.val)
    rw [map_add,map_zsmul,readHorizontal h]
    congr 1
    funext q p
    exact LinearMap.ext (O.differential (B.c p) ((y.property q).2 p))
  sq i x := by
    obtain ⟨y,rfl⟩ := (O.forms B i).surjective x
    change O.forms B (i+1+1) ((B.double.diff (i+1)).hom ((O.forms B (i+1)).symm
      (O.forms B (i+1) ((B.double.diff i).hom ((O.forms B i).symm (O.forms B i y)))))) = 0
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact (congrArg (O.forms B (i+1+1))
      (show (B.double.diff (i+1)).hom ((B.double.diff i).hom y) = 0 from
        Subtype.ext (B.double.dd i y.val))).trans (map_zero _)

omit h in
theorem rel_d (T : RelativeHom B L m) (i : ℤ) :
    T.complex.d i (i+1) = ModuleCat.ofHom (T.d i) := CochainComplex.of_d _ _ _ _

def wedgeIso (h : Compatible B L O) : B.total ≅ (relative h).complex :=
  HomologicalComplex.Hom.isoOfComponents (C₁ := B.total) (C₂ := (relative h).complex)
    (fun i => (O.forms B i).toModuleIso)
    (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      rw [rel_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => by
        change O.forms B _ ((B.double.diff i).hom ((O.forms B i).symm (O.forms B i x))) =
          O.forms B _ (B.double.total.d i (i+1) x)
        rw [LinearEquiv.symm_apply_apply,B.double.total_d]
        rfl))

end Orientation
end
end Commuting.V2
