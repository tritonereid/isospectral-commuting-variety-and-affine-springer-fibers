import Commuting.Flags.Finite

/-! Every flagged point of the union is simultaneously conjugate to
a Cartan pair with the distinguished flag. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H) (A : Adjoint k L G)
    [FiniteDimensional k L]

def origin : C.Flags A := ((1:G) : C.Flags A)

theorem origin_mem (a : H) : (a : L) ∈ C.bAt A (C.origin A) := by
  rw [origin,bAt_mk,inv_one,A.one]
  exact C.cartan_le a.property

def standard (a b : H) : C.Fibre A (a:L) (b:L) :=
  ⟨C.origin A,C.origin_mem A a,C.origin_mem A b⟩

def translate (g : G) (x y : L) :
    C.Fibre A x y ≃ C.Fibre A (A.act g x) (A.act g y) where
  toFun f := ⟨g • f.val,(C.smul_mem A g _ x).mpr f.property.1,(C.smul_mem A g _ y).mpr f.property.2⟩
  invFun f := ⟨g⁻¹ • f.val,by
    simpa only [A.inv] using (C.smul_mem A g⁻¹ _ _).mpr f.property.1,by
    simpa only [A.inv] using (C.smul_mem A g⁻¹ _ _).mpr f.property.2⟩
  left_inv _ := Subtype.ext (inv_smul_smul _ _)
  right_inv _ := Subtype.ext (smul_inv_smul _ _)

theorem cartan_open (D : Diagonal H) (a b : H) (p : Regular H a ∨ Regular H b) :
    OpenPair A H a b :=
  ⟨zero_on_cartan H D a.property b.property, p.imp (fun ha => ⟨1,a,ha,A.one _⟩)
    (fun hb => ⟨1,b,hb,A.one _⟩)⟩

variable [CharZero k] [IsTriangularizable k H L] (D : Diagonal H)
    {F : L ≃ₗ[k] Dual k L} (inv : Invariant F) (E : C.Exponentials A)

include D inv E in
theorem orbit_first (x y : L) (p : RegularSemisimple A H x) (hy : ⁅x,y⁆ = 0)
    (f : C.Flags A) (hf : x ∈ C.bAt A f) :
    ∃ (g : G) (a b : H), Regular H a ∧ A.act g a = x ∧ A.act g b = y ∧ g • C.origin A = f := by
  obtain ⟨g,t,ht,rfl⟩ := p
  obtain ⟨s,rfl⟩ := (moved_centralizer D (A.act g) t ht y).mp hy
  obtain ⟨w,rfl⟩ := (C.sheet_range A D inv E t ht g f).mp hf
  induction w using QuotientGroup.induction_on with
  | _ n =>
    refine ⟨g*n.val,A.linear H n⁻¹ t,A.linear H n⁻¹ s,
      A.regular_action H D (n⁻¹ : A.normalizer H) _ ht,?_,?_,?_⟩
    · change A.act (g*n.val) (A.act n.val⁻¹ t) = _
      rw [A.mul,A.inv']
    · change A.act (g*n.val) (A.act n.val⁻¹ s) = _
      rw [A.mul,A.inv']
    · change ((g*n.val*1 : G) : C.Flags A) = ((g*n.val : G) : C.Flags A)
      rw [mul_one]

include D inv E in
theorem orbit (x y : L) (p : OpenPair A H x y) (f : C.Fibre A x y) :
    ∃ (g : G) (a b : H), (Regular H a ∨ Regular H b) ∧
      A.act g a = x ∧ A.act g b = y ∧ g • C.origin A = f.val := by
  rcases p with ⟨he,h|h⟩
  · obtain ⟨g,a,b,ha,hx,hy,hf⟩ := C.orbit_first A D inv E x y h he f.val f.property.1
    exact ⟨g,a,b,Or.inl ha,hx,hy,hf⟩
  · have he' : ⁅y,x⁆ = 0 := by rw [← lie_skew,he,neg_zero]
    obtain ⟨g,b,a,hb,hy,hx,hf⟩ := C.orbit_first A D inv E y x h he' f.val f.property.2
    exact ⟨g,a,b,Or.inr hb,hx,hy,hf⟩

omit [IsTriangularizable k H L] in
theorem regular_smul (a : H) (ha : Regular H a) (s : k) (hs : s ≠ 0) : Regular H (s • a) := by
  intro α
  change Weight.toLinear k H L α.val (s • a) ≠ 0
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero hs (ha α)

end
end Commuting.Flag.Chamber
