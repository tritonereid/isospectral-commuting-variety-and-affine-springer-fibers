import Commuting.V2.Blocks
import Commuting.LayerV2.Leading

/-! The vertical and horizontal signs agree with cochain shift.
A new choice of first frame can only increase the Cartan degree. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2 GlobalDual
noncomputable section
universe u
variable {k R M N T : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T] {r : ℕ}
  {S : Nerve k R} (B : Bundle S M) (U : Bundle S N)
  (D : Splitting k T N M) (b : Basis (Fin r) k T)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace Bundle

structure Compatible : Prop where
  cycles : ∀ {q} (p : S.P q) x, B.c p x = U.c p (D.p x)
  fix : ∀ {q} (i : Fin (q+2)) p x, B.f i p (D.a x) = D.a x
  project : ∀ {q} (i : Fin (q+2)) p x, D.p (B.f i p x) = U.f i p (D.p x)

def readComponent (q j : ℕ) (s : Indices r j) : S.A M q →ₗ[R] S.A N q where
  toFun x p := read D b j s (x p)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := funext fun p => map_smul (read D b j s) (S.base q a p) (x p)

def readAll (j : ℕ) (s : Indices r j) : B.double.All →ₗ[R] U.double.All :=
  LinearMap.pi fun q => (readComponent D b q j s).comp (LinearMap.proj q)

variable {B U D} (h : Compatible B U D)
include h

theorem readV {i : ℤ} (x : B.Term i) (j : ℕ) (s : Indices r j) :
    B.readAll U D b j s (B.double.V x.val) =
      (j:ℤ).negOnePow • U.double.V (B.readAll U D b j s x.val) := by
  funext q p
  have H := congrArg Subtype.val (coord_δ D b (B.c p) (U.c p) (h.cycles p)
    (q-i) (q-i-1) (by omega) (B.value x q p) j s)
  change _ = (-1:k)^j • contraction _ (read D b j s _) at H
  rw [← Int.cast_negOnePow_natCast,Int.cast_smul_eq_zsmul] at H
  exact H

theorem readH {i : ℤ} (x : B.Term i) (j : ℕ)
    (hx : AtLeast (B.coordEquiv U D b i x) j) (s : Indices r j) :
    B.readAll U D b j s (B.double.H x.val) = U.double.H (B.readAll U D b j s x.val) := by
  funext q
  cases q with
  | zero => exact map_zero (readComponent D b 0 j s)
  | succ q =>
    change readComponent D b _ j s (B.double.alt q (x.val q)) =
      U.double.alt q (readComponent D b q j s (x.val q))
    rw [B.double.alt_apply,U.double.alt_apply,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    congr 1
    funext p
    refine congrArg Subtype.val (coord_res D b (B.f a p) (U.f a p) (h.fix a p)
      (h.project a p) (q-i) (B.value x q (S.drop a p)) j ?_ s)
    intro m hm
    funext t
    exact Subtype.ext (congrArg (fun z : Indices r m → U.Term (i+m) =>
      (z t).val q (S.drop a p)) (hx m hm))

omit h in
theorem val_d (F : Double R) (i l : ℤ) (hil : i + 1 = l) (x : F.total.X i) :
    (F.total.d i l x).val = F.d i x.val := by
  subst l
  rw [F.total_d]
  rfl

def triangular : Triangular U.total B.total r where
  coord := B.coordEquiv U D b
  leading i l j hil x hx s := by
    apply U.term_ext (i := l+j)
    have hd : B.readAll U D b j s (B.double.d i x.val) =
        (j:ℤ).negOnePow • U.double.d (i+j) (B.readAll U D b j s x.val) := by
      have hstep (F : Double R) (a : ℤ) (z : F.All) :
          F.d a z = F.V z + (a.negOnePow : ℤ) • F.H z := rfl
      rw [hstep,hstep,map_add,map_zsmul,readV b h x,readH b h x j hx,smul_add,
        Units.smul_def,Units.smul_def,smul_smul,Int.negOnePow_add,Units.val_mul,← mul_assoc,
        mul_comm (↑(j:ℤ).negOnePow : ℤ) (↑i.negOnePow : ℤ),mul_assoc,
        ← Units.val_mul,Int.units_mul_self,Units.val_one,mul_one]
    intro q p
    change (B.readAll U D b j s (B.double.total.d i l x).val) q p =
      ((j:ℤ).negOnePow • (U.double.total.d (i+j) (l+j) (B.block U D b i j s x)).val : U.double.All) q p
    rw [val_d _ _ _ hil,val_d _ _ _ (by omega),hd]
    rfl

end Bundle
end
end Commuting.V2
