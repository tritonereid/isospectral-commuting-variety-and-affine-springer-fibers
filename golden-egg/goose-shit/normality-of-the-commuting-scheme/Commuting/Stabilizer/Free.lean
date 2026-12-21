import Commuting.Stabilizer.Opposite
import Commuting.Stabilizer.Grade
import Commuting.Reductive.Action

/-! A Weyl element fixing a regular Cartan element is the identity.
No classification of root systems or prior reflection-group identification
is needed. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [Group G] {A : Adjoint k L G}
    [FiniteDimensional k L] [IsTriangularizable k H L]
    (U : A.Affine) (E : A.Integrates) (D : Diagonal H)
    {F : L ≃ₗ[k] Dual k L} (inv : Invariant F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

section
variable [Finite (A.W H)] (g : A.normalizer H) (C : Chamber H)
    (hg : ∀ x ∈ C.opposite.pos, A.act g x ∈ C.opposite.pos)
include U E D inv hg

theorem regular_fixed (a : H) (ha : Regular H a) : A.linear H g a = a := by
  classical
  letI := Fintype.ofFinite (A.W H)
  let B := rootPairing_of_invariance D F inv
  let T := C.system A
  let y := fun h => A.act h a
  have h1 : Function.Bijective (T 1) := C.nonsingular A B 1 (by intro x hx; rwa [A.one])
  have h2 : Function.Bijective (T g) := C.nonsingular A B g hg
  let v := finBasis k C.Space
  let e := v.map (LinearEquiv.ofBijective _ h1)
  let z := fun b : H => ((0,C.ofT b) : C.Space)
  have he (f : A.normalizer H) : T f (z (A.linear H f a)) = y f := by
    change A.act f 0 + A.act f a = _
    rw [equiv_zero,zero_add]
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  let q := (C.project B).comp (LinearMap.snd k C.opposite.pos C.b)
  let m := l.comp q
  let s := fun w : A.W H => l (A.action H w a)
  have fin (r : G) (x : C.Space) (h : T r x = y r) : ∃ w, m x = s w := by
    obtain ⟨w,hw⟩ := C.orbit_value A B E D inv a ha r x h
    exact ⟨w,congrArg l hw⟩
  have hh : T 1 (z a) = y 1 := by
    change A.act 1 0 + (a:L) = A.act 1 a
    rw [A.one,A.one,zero_add]
  have h := Stabilizer.constant U e v T y (C.system_coeff A U)
    (fun l => U.regular a l) s m fin g 1 h2 h1 _ _ (he g) hh
  change l (C.project B (C.ofT (A.linear H g a))) = l (C.project B (C.ofT a)) at h
  rwa [C.project_left,C.project_left] at h

theorem chamber_fixed (x : H) : A.linear H g x = x := by
  obtain ⟨a,ha⟩ := regular_exists H
  have hf := regular_fixed U E D inv g C hg a ha
  by_contra hn
  have e : (Polynomial.X : Polynomial k) = 0 := by
    apply cartan_line H a x ha
    intro t ht
    rw [Polynomial.eval_X]
    have h := regular_fixed U E D inv g C hg _ ht
    rw [map_add,map_smul,hf,add_right_inj,← sub_eq_zero,← smul_sub] at h
    exact (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  exact Polynomial.X_ne_zero e
end

include U E D inv in
theorem trivial_stabilizer [Finite (A.W H)] (h : H) (reg : Regular H h)
    (w : A.W H) (hw : A.action H w h = h) : w = 1 := by
  induction w using QuotientGroup.induction_on with
  | _ g =>
    have e : A.act g h = h := congrArg Subtype.val hw
    obtain ⟨C,hc⟩ := compatible_chamber h reg
    have hp := fixed_chamber A g D h e C.opposite
      (fun α β he => congrArg Neg.neg (hc α β he))
    apply QuotientGroup.eq_one_iff _ |>.mpr
    exact LinearEquiv.ext (chamber_fixed U E D inv g C hp)

variable [IsAlgClosed k] [HasCentralRadical k L] (c : A.FixesCenter)

omit [IsTriangularizable k H L] in
include U E c in
theorem free (h : H) (reg : Regular H h) :
    Function.Injective (fun w : A.W H => A.action H w h) := by
  let D := Reductive.diagonal H
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  intro w v he
  apply inv_mul_eq_one.mp
  apply trivial_stabilizer U E D (Reductive.invariant k L) h reg
  change A.action H w h = A.action H v h at he
  rw [map_mul,map_inv]
  change (A.action H w).symm (A.action H v h) = _
  rw [← he,LinearEquiv.symm_apply_apply]
end
end Commuting.Flag
