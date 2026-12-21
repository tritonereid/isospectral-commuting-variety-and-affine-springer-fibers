import Commuting.Flags.Orbit
import Commuting.SheetLine
import Commuting.Synthesis

/-! The trace on the actual point fibres. The geometric inputs are
equivariance and compatibility with the restrictions of the local
transpose to the two kinds of lines through the distinguished flag. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
universe u v w
variable {k L G : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H) (A : Adjoint k L G)
    [FiniteDimensional k L]

abbrev Functionals := ∀ x y : L, (C.Fibre A x y → k) →ₗ[k] k

open scoped Classical in
def coeff (t : C.Functionals A) (a b : H) :=
  weights (t a b) (C.standard A a b)

/-- Input before applying Lemma 3. The fibre is defined by the two
incidence conditions on G/B. No labelling by a Weyl group, scalar
multiple formula, or nonvanishing of the coefficients is assumed. -/
structure PointTrace where
  t : C.Functionals A
  equivariant : ∀ x y : L, OpenPair A H x y → ∀ g : G,
    ∀ z : C.Fibre A (A.act g x) (A.act g y) → k,
      t (A.act g x) (A.act g y) z = t x y (z ∘ C.translate A g x y)
  rows : ∀ a, Regular H a → ∀ b c, ∃ P : SheetLine.{u,v,w} k, ∀ r : k,
    (P.transpose 1).eval r = C.coeff A t a (b + r • (c-b))
  cols : ∀ b, Regular H b → ∀ a c, ∃ P : SheetLine.{u,v,w} k, ∀ r : k,
    (P.transpose 1).eval r = C.coeff A t (a + r • (c-a)) b

namespace PointTrace
variable {C A} (T : PointTrace.{u,v,w} C A)

theorem rows_unit (a : H) (ha : Regular H a) : UnitOnLines (C.coeff A T.t a) := by
  intro b c
  obtain ⟨P,hp⟩ := T.rows a ha b c
  exact ⟨P.transpose 1,P.unit.1,by simpa using hp 0,by simpa [add_comm] using hp 1⟩

theorem cols_unit (b : H) (hb : Regular H b) :
    UnitOnLines (fun a => C.coeff A T.t a b) := by
  intro a c
  obtain ⟨P,hp⟩ := T.cols b hb a c
  exact ⟨P.transpose 1,P.unit.1,by simpa using hp 0,by simpa [add_comm] using hp 1⟩

theorem weight_standard (D : Diagonal H) (a b : H) (h : Regular H a ∨ Regular H b)
    (g : G) [DecidableEq (C.Fibre A (A.act g a) (A.act g b))] :
    weights (T.t (A.act g a) (A.act g b))
      (C.translate A g a b (C.standard A a b)) = C.coeff A T.t a b := by
  classical
  unfold coeff weights
  rw [T.equivariant a b (cartan_open A D a b h) g]
  apply congrArg (T.t a b)
  ext f
  simp only [Function.comp_apply,Pi.single_apply]
  exact if_congr (C.translate A g a b).injective.eq_iff rfl rfl

variable [CharZero k] [IsTriangularizable k H L] (D : Diagonal H)
    {F : L ≃ₗ[k] Dual k L} (inv : Invariant F) (E : C.Exponentials A)

include D inv E in
theorem from_cartan (x y : L) (p : OpenPair A H x y) [DecidableEq (C.Fibre A x y)]
    (f : C.Fibre A x y) :
    ∃ a b : H, (Regular H a ∨ Regular H b) ∧ weights (T.t x y) f = C.coeff A T.t a b := by
  obtain ⟨g,a,b,h,rfl,rfl,he⟩ := C.orbit A D inv E x y p f
  have e : C.translate A g a b (C.standard A a b) = f := Subtype.ext he
  exact ⟨a,b,h,e ▸ T.weight_standard D a b h g⟩

include D inv E in
theorem lemmaThree [Finite (A.W H)] :
    ∃ c : kˣ, ∀ x y, OpenPair A H x y → ∀ f : C.Fibre A x y → k,
      T.t x y f = (c:k) * Algebra.trace k (C.Fibre A x y → k) f := by
  classical
  obtain ⟨a,ha⟩ := regular_exists H
  obtain ⟨p,hp,he,_⟩ := T.rows_unit a ha a 0
  have hu : IsUnit (C.coeff A T.t a a) := by
    rw [← he]
    exact hp.map (Polynomial.evalRingHom (0:k))
  refine ⟨hu.unit,?_⟩
  intro x y h f
  obtain ⟨e⟩ := C.fibre_open A D inv E x y h
  letI := Finite.of_equiv _ e
  letI := Fintype.ofFinite (C.Fibre A x y)
  rw [TracePairing.splitTrace_eq]
  exact scalar_trace (T.t x y) (Regular H) _ T.rows_unit T.cols_unit ha ha
    (T.from_cartan D inv E x y h) f

variable {ι M : Type u} [Fintype ι] (e : Basis ι k L) [CommRing M] [Algebra (Coord e) M]
    (t : M →ₗ[Coord e] Coord e)

def Compatible : Prop :=
  ∀ x y : L, ∀ p : OpenPair A H x y, Commuting.point e x y p.1 (t 1) = T.t x y 1

include D inv E in
theorem unit [Finite (A.W H)] (ht : T.Compatible e t) :
    IsUnit (component (totalPiece e) 0 (t 1)) := by
  classical
  letI := Fintype.ofFinite (A.W H)
  obtain ⟨c,hc⟩ := T.lemmaThree D inv E
  obtain ⟨a,ha⟩ := regular_exists H
  apply unit_component e _ a ((c:k) * (Fintype.card (A.W H) : k))
    (mul_ne_zero c.ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  intro s hs
  have hop : OpenPair A H (s • (a:L)) 0 :=
    cartan_open A D (s • a) 0 (Or.inl (regular_smul a ha s hs))
  obtain ⟨q⟩ := C.fibre_open A D inv E _ _ hop
  letI := Fintype.ofEquiv _ q
  rw [ht _ _ hop,hc _ _ hop,TracePairing.splitTrace_eq]
  change _ * (∑ _ : C.Fibre A (s • (a:L)) 0, (1:k)) = _
  simp [Fintype.card_congr q.symm]

include D inv E in
theorem split [Finite (A.W H)] (ht : T.Compatible e t)
    (U : kˣ × kˣ →* (M ≃+* M))
    (comm : ∀ u v x, U (u,v) (algebraMap (Coord e) M x) = algebraMap _ _ (dilation e u v x)) :
    ∃ p : M →ₗ[Coord e] Coord e, Function.LeftInverse p (algebraMap (Coord e) M) := by
  apply retract_of_value (k := k) (T.unit D inv E e t ht)
  exact extract_origin e _ (stable_values _ _ (comm (two k) (two k))) _ ⟨t,rfl⟩

end PointTrace
end
end Commuting.Flag.Chamber
