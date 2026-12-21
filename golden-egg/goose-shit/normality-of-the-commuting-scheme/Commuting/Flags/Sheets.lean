import Commuting.Flags.Incidence
import Commuting.Flags.Conjugacy
import Commuting.Flags.Normalizer

/-! Field-valued fibres of the simultaneous Grothendieck resolution
over the union where one entry is regular semisimple. The result is
a bijection of sets. It does not assert étaleness of a morphism. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section

variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H) (A : Adjoint k L G)
    [FiniteDimensional k L] (D : Diagonal H)

def point : A.W H → C.Flags A :=
  Quotient.lift (fun g : A.normalizer H => ((g : G) : C.Flags A)) (by
    intro g f he
    apply QuotientGroup.eq.mpr
    exact C.centralizer_le A D (g⁻¹*f : A.normalizer H)
      ((A.centralizes H _).mp (QuotientGroup.leftRel_apply.mp he)))

theorem point_mk (g : A.normalizer H) :
    C.point A D (g : A.W H) = ((g : G) : C.Flags A) := rfl

theorem point_contains (w : A.W H) (h : H) : (h:L) ∈ C.bAt A (C.point A D w) := by
  induction w using QuotientGroup.induction_on with
  | _ g =>
    rw [point_mk,bAt_mk]
    exact C.cartan_le ((g⁻¹).property _ h.property)

variable [IsTriangularizable k H L] {F : L ≃ₗ[k] Dual k L} (inv : Invariant F)

include inv in
theorem point_injective : Function.Injective (C.point A D) := by
  intro w v
  induction w using QuotientGroup.induction_on with
  | _ g =>
    induction v using QuotientGroup.induction_on with
    | _ f =>
      intro he
      apply QuotientGroup.eq.mpr
      exact (A.trivial_iff H D (rootPairing_of_invariance D F inv) C (g⁻¹*f)).mp
        (QuotientGroup.eq.mp he)

variable [CharZero k] (E : C.Exponentials A) (h : H) (reg : Regular H h)

include D inv E reg in
theorem point_range (f : C.Flags A) :
    (h : L) ∈ C.bAt A f ↔ ∃ w, C.point A D w = f := by
  refine ⟨?_,by rintro ⟨w,rfl⟩; exact C.point_contains A D w h⟩
  induction f using QuotientGroup.induction_on with
  | _ g =>
    intro hg
    obtain ⟨u,hu,hn⟩ := C.moves_to_cartan A E D h reg inv g⁻¹ hg
    let n : A.normalizer H := ⟨u*g⁻¹,hn⟩
    refine ⟨(n⁻¹ : A.normalizer H),?_⟩
    rw [point_mk]
    change (((u*g⁻¹)⁻¹ : G) : C.Flags A) = _
    rw [mul_inv_rev,inv_inv]
    exact QuotientGroup.mk_mul_of_mem _ ((C.subgroup A).inv_mem hu)

def sheet (g : G) (w : A.W H) := g • C.point A D w

omit [IsTriangularizable k H L] [CharZero k] in
theorem on_sheet (g : G) (w : A.W H) (a : H) :
    A.act g a ∈ C.bAt A (C.sheet A D g w) :=
  (C.smul_mem A g _ a).mpr (C.point_contains A D w a)

include D inv E reg in
theorem sheet_range (g : G) (f : C.Flags A) :
    A.act g h ∈ C.bAt A f ↔ ∃ w, C.sheet A D g w = f := by
  rw [← C.smul_mem A g⁻¹ f,A.inv,C.point_range A D inv E h reg]
  exact exists_congr fun w => eq_inv_smul_iff

include inv in
omit [CharZero k] in
theorem sheet_injective (g : G) : Function.Injective (C.sheet A D g) :=
  fun _ _ e => C.point_injective A D inv (MulAction.injective g e)

def Fibre (x y : L) := {f : C.Flags A // x ∈ C.bAt A f ∧ y ∈ C.bAt A f}

include D inv E reg in
theorem commuting_partner (g : G) (y : L) (hy : ⁅A.act g h,y⁆ = 0)
    (f : C.Flags A) (hx : A.act g h ∈ C.bAt A f) : y ∈ C.bAt A f := by
  obtain ⟨w,rfl⟩ := (C.sheet_range A D inv E h reg g f).mp hx
  obtain ⟨a,rfl⟩ := (moved_centralizer D (A.act g) h reg y).mp hy
  exact C.on_sheet A D g w a

def fibreEquiv (g : G) (y : L) (hy : ⁅A.act g h,y⁆ = 0) :
    A.W H ≃ C.Fibre A (A.act g h) y :=
  Equiv.ofBijective (fun w => ⟨C.sheet A D g w,C.on_sheet A D g w h,
    C.commuting_partner A D inv E h reg g y hy _ (C.on_sheet A D g w h)⟩) (by
      constructor
      · exact fun _ _ e => C.sheet_injective A D inv g (congrArg Subtype.val e)
      · intro f
        obtain ⟨w,hw⟩ := (C.sheet_range A D inv E h reg g f.val).mp f.property.1
        exact ⟨w,Subtype.ext hw⟩)

def swap (x y : L) : C.Fibre A x y ≃ C.Fibre A y x where
  toFun f := ⟨f.val,f.property.symm⟩
  invFun f := ⟨f.val,f.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def RegularSemisimple (A : Adjoint k L G) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra] (z : L) : Prop := ∃ (g : G) (a : H), Regular H a ∧ A.act g a = z

def OpenPair (A : Adjoint k L G) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra] (x y : L) : Prop :=
  ⁅x,y⁆ = 0 ∧ (RegularSemisimple A H x ∨ RegularSemisimple A H y)

include D inv E in
theorem fibre_open (x y : L) (p : OpenPair A H x y) :
    Nonempty (A.W H ≃ C.Fibre A x y) := by
  rcases p with ⟨hy,⟨g,a,ha,rfl⟩|⟨g,a,ha,rfl⟩⟩
  · exact ⟨C.fibreEquiv A D inv E a ha g y hy⟩
  · have hx : ⁅A.act g a,x⁆ = 0 := by rw [← lie_skew,hy,neg_zero]
    exact ⟨(C.fibreEquiv A D inv E a ha g x hx).trans (C.swap A _ _)⟩

end
end Commuting.Flag.Chamber
