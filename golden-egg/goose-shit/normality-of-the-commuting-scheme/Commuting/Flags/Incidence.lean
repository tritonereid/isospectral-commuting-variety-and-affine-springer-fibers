import Commuting.Flags.Action
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The tautological Borel and positive subalgebras on G/B.
We define both by descent, then show the Cartan coordinates on b
are independent of the representative of the flag. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section

variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H) (A : Adjoint k L G)
    [FiniteDimensional k L]

abbrev Flags := G ⧸ C.subgroup A

def subAt (S : LieSubalgebra k L)
    (stable : ∀ g ∈ C.subgroup A, ∀ x : L, A.act g x ∈ S ↔ x ∈ S) :
    C.Flags A → LieSubalgebra k L :=
  Quotient.lift (fun g : G => LieSubalgebra.comap (A.act g⁻¹).toLieHom S) (by
    intro g f h
    have he : g⁻¹*f ∈ C.subgroup A := QuotientGroup.leftRel_apply.mp h
    ext x
    change A.act g⁻¹ x ∈ S ↔ A.act f⁻¹ x ∈ S
    have ht := stable _ he (A.act f⁻¹ x)
    rwa [A.mul,A.inv'] at ht)

def bAt := C.subAt A C.b (fun _ h => C.mem_iff A h)

theorem bAt_mk (g : G) (x : L) :
    x ∈ C.bAt A (g : C.Flags A) ↔ A.act g⁻¹ x ∈ C.b := Iff.rfl

theorem maps_n {g : G} (hg : g ∈ C.subgroup A) {x : L} (hx : x ∈ C.n) :
    A.act g x ∈ C.n := by
  have h := C.n.add_mem (hg x (C.pos_le hx)) hx
  rwa [sub_add_cancel] at h

theorem mem_n_iff {g : G} (hg : g ∈ C.subgroup A) (x : L) :
    A.act g x ∈ C.n ↔ x ∈ C.n :=
  ⟨fun hx => by simpa only [A.inv] using C.maps_n A ((C.subgroup A).inv_mem hg) hx,
    C.maps_n A hg⟩

def nAt := C.subAt A C.n (fun _ h => C.mem_n_iff A h)

theorem nAt_mk (g : G) (x : L) :
    x ∈ C.nAt A (g : C.Flags A) ↔ A.act g⁻¹ x ∈ C.n := Iff.rfl

theorem bracketAt (D : Diagonal H) (f : C.Flags A) {x y : L}
    (hx : x ∈ C.bAt A f) (hy : y ∈ C.bAt A f) : ⁅x,y⁆ ∈ C.nAt A f := by
  induction f using QuotientGroup.induction_on with
  | _ g =>
    rw [nAt_mk,LieEquiv.map_lie]
    exact C.commutator D hx hy

theorem smul_mem (g : G) (f : C.Flags A) (x : L) :
    A.act g x ∈ C.bAt A (g • f) ↔ x ∈ C.bAt A f := by
  induction f using QuotientGroup.induction_on with
  | _ a =>
    change A.act (g*a)⁻¹ (A.act g x) ∈ C.b ↔ A.act a⁻¹ x ∈ C.b
    rw [mul_inv_rev,A.mul,A.inv]

def frame (f : C.Flags A) (g : G) (e : (g : C.Flags A) = f) :
    C.bAt A f ≃ₗ[k] C.b where
  toFun x := ⟨A.act g⁻¹ x,(C.bAt_mk A g x).mp (e.symm ▸ x.property)⟩
  invFun x := ⟨A.act g x,by rw [← e,bAt_mk,A.inv]; exact x.property⟩
  map_add' x y := Subtype.ext (equiv_add (A.act g⁻¹) x y)
  map_smul' r x := Subtype.ext (equiv_smul (A.act g⁻¹) r x)
  left_inv _ := Subtype.ext (A.inv' _ _)
  right_inv _ := Subtype.ext (A.inv _ _)

variable [IsTriangularizable k H L] {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)

def residue (f : C.Flags A) : C.bAt A f →ₗ[k] H :=
  (C.project B).comp (C.frame A f (Quotient.out f) (Quotient.out_eq f)).toLinearMap

theorem residue_of_rep (f : C.Flags A) (g : G) (e : (g : C.Flags A) = f) (x : C.bAt A f) :
    C.residue A B f x = C.project B (C.frame A f g e x) := by
  let a := Quotient.out f
  have ha : (a : C.Flags A) = f := Quotient.out_eq f
  have he : a⁻¹*g ∈ C.subgroup A := QuotientGroup.eq.mp (ha.trans e.symm)
  change C.project B (C.frame A f a ha x) = _
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker,range_ofN]
  change A.act a⁻¹ x - A.act g⁻¹ x ∈ C.pos
  have h := he _ (C.frame A f g e x).property
  change A.act (a⁻¹*g) (A.act g⁻¹ x) - A.act g⁻¹ x ∈ C.pos at h
  rwa [A.mul,A.inv'] at h

theorem residue_zero (f : C.Flags A) (x : C.bAt A f) :
    C.residue A B f x = 0 ↔ (x : L) ∈ C.nAt A f := by
  let g := Quotient.out f
  have he : (g : C.Flags A) = f := Quotient.out_eq f
  rw [C.residue_of_rep A B f g he,← LinearMap.mem_ker,ker,range_ofN]
  change A.act g⁻¹ x ∈ C.n ↔ _
  rw [← C.nAt_mk A g,he]

theorem residue_surjective (f : C.Flags A) : Function.Surjective (C.residue A B f) :=
  (C.project_surjective B).comp (C.frame A f (Quotient.out f) (Quotient.out_eq f)).surjective

def abelianizationAt (f : C.Flags A) :
    (C.bAt A f ⧸ ((C.nAt A f).toSubmodule.comap (C.bAt A f).incl.toLinearMap)) ≃ₗ[k] H :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker (C.residue A B f)) (by
    ext x
    exact (C.residue_zero A B f x).symm)).trans
    ((C.residue A B f).quotKerEquivOfSurjective (C.residue_surjective A B f))

end
end Commuting.Flag.Chamber
