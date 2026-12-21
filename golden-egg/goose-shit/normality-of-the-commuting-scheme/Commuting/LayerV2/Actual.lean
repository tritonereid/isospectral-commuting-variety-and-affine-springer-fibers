import Commuting.V2.Nerve
import Commuting.LayerV2.Polynomial
import Commuting.FormsV2.Four

/-! The two bundles on the frame nerve. Each change of coordinates is the
dual of transport between representatives of the same Borel. -/
namespace Commuting.V2
open Module LieAlgebra Flag Exterior LayerV2 FormsV2
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (e : Basis ι k L) (C : Chamber H) (t : Basis κ k H)

def nerve : Nerve k (FourCoordinates ι κ k) where
  P := P C
  poly := poly C
  drop := P.drop
  twice := P.drop_drop
  base := four e C t
  regular := four_regular e C t
  stable i p a := four_pull e C t _ i.succAbove p a

private def bundle {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (z : ∀ {q}, P C q → V) (a : ∀ {q}, P C q → Fin (q+1) → Fin (q+1) → V →ₗ[k] V)
    (ha : ∀ {q} (p : P C q) i j l, (a p i j).comp (a p j l) = a p i l)
    (hp : ∀ {q} (i : Fin (q+2)) p j l,
      a (P.drop i p) j l = a p (i.succAbove j) (i.succAbove l))
    (hz : ∀ {q} (i : Fin (q+2)) p, a p (i.succAbove 0) 0 (z p) = z (P.drop i p))
    (rz : ∀ q, Regular C q z)
    (ra : ∀ q i j v, Regular C q (fun p => a p i j v)) :
    Bundle (nerve e C t) (Dual k V) where
  c p := Dual.eval k V (z p)
  f i p := (a p (i.succAbove 0) 0).dualMap
  natural i p l := congrArg l (hz i p)
  comp i j p := by
    simp only [nerve,LinearMap.dualMap_comp_dualMap,hp,ha,Fin.succAbove_succAbove_succAbove_predAbove]
  vertical {q} x hx := by
    have h : Regular C q x := hx
    let d : V →ₗ[k] ExteriorAlgebra k (Dual k V) →ₗ[k] ExteriorAlgebra k (Dual k V) :=
      CliffordAlgebra.contractLeft.comp (Dual.eval k V)
    exact h.app (a := fun p => d (z p)) (fun w => (rz q).linear (d.flip w))
  horizontal {q} i x hx := by
    have h : Regular C q x := hx
    let g := fun p : P C (q+1) => a p (i.succAbove 0) 0
    exact (h.pull i.succAbove).app
      (a := fun p => (ExteriorAlgebra.map (g p).dualMap).toLinearMap)
      (regular_exterior (poly C _) (fun p => (g p).dualMap)
        (regular_dual (poly C _) g (ra _ _ _)))

omit [IsAlgClosed k] [HasCentralRadical k L] in
theorem borel_pull {p q : ℕ} (a : Fin (p+1) → Fin (q+1)) (z : P C q) (i j : Fin (p+1)) :
    (P.pull a z).borel i j = z.borel (a i) (a j) :=
  LinearMap.ext fun _ => Subtype.ext rfl

def borel : Bundle (nerve e C t) (Dual k C.b) :=
  bundle e C t (V := C.b) (fun p => C.ofN (p.bracket 0)) P.borel P.borel_comp
    (fun i p => borel_pull C i.succAbove p) (fun i p => p.borel_bracket (i.succAbove 0) 0)
    (fun q => (regular_bracket C q 0).linear C.ofN) (regular_borel C)

def nil : Bundle (nerve e C t) (Dual k C.pos) :=
  bundle e C t (fun p => p.bracket 0) P.nil P.nil_comp
    (fun _ _ _ _ => rfl) (fun i p => p.nil_bracket (i.succAbove 0) 0)
    (fun q => regular_bracket C q 0) (regular_nil C)

abbrev dualSplit := C.fibre (FormsV2.pair H)

variable {q : ℕ}

theorem borel_c (p : P C q) (x : Dual k C.b) :
    (borel e C t).c p x = (nil e C t).c p ((dualSplit C).p x) :=
  (C.fibre_p (FormsV2.pair H) x (p.bracket 0)).symm

theorem borel_fix (i : Fin (q+2)) (p : P C (q+1)) (u : Dual k H) :
    (borel e C t).f i p ((dualSplit C).a u) = (dualSplit C).a u :=
  LinearMap.ext fun v =>
    (C.fibre_a (FormsV2.pair H) u _).trans
      ((congrArg u (p.borel_project (i.succAbove 0) 0 v)).trans
        (C.fibre_a (FormsV2.pair H) u v).symm)

theorem borel_project (i : Fin (q+2)) (p : P C (q+1)) (x : Dual k C.b) :
    (dualSplit C).p ((borel e C t).f i p x) = (nil e C t).f i p ((dualSplit C).p x) :=
  LinearMap.ext fun v =>
    (C.fibre_p (FormsV2.pair H) _ v).trans
      ((congrArg x (p.borel_ofN (i.succAbove 0) 0 v)).trans
        (C.fibre_p (FormsV2.pair H) x _).symm)

end
end Commuting.V2
