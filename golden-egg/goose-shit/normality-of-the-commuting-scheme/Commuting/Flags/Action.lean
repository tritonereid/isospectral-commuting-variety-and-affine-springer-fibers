import Commuting.Roots.Centralizer
import Commuting.Isospectral

/-! The action on flags at the level of field-valued points. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section

structure Adjoint (k L G : Type*) [Field k] [LieRing L] [LieAlgebra k L] [Group G] where
  act : G → L ≃ₗ⁅k⁆ L
  mul : ∀ g g' x, act (g*g') x = act g (act g' x)

variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (A : Adjoint k L G)

namespace Adjoint

@[simp] theorem one (x : L) : A.act 1 x = x :=
  inj (A.act 1) ((A.mul 1 1 x).symm.trans (by rw [one_mul]))

@[simp] theorem inv (g : G) (x : L) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.mul,inv_mul_cancel,A.one]

@[simp] theorem inv' (g : G) (x : L) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.mul,mul_inv_cancel,A.one]

theorem inverse_mem {S : Submodule k L} [FiniteDimensional k L] {g : G}
    (hs : ∀ x ∈ S, A.act g x ∈ S) {y : L} (hy : y ∈ S) : A.act g⁻¹ y ∈ S := by
  let f : S →ₗ[k] S := {
    toFun x := ⟨A.act g x,hs _ x.property⟩
    map_add' x y := Subtype.ext (equiv_add (A.act g) x y)
    map_smul' a x := Subtype.ext (equiv_smul (A.act g) a x) }
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (inj _ (congrArg Subtype.val h))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨y,hy⟩
  have he : A.act g x = y := congrArg Subtype.val hx
  rw [← he,A.inv]
  exact x.property

variable [FiniteDimensional k L] (D : Diagonal H)

def orbit : OrbitData k L G where
  t := H.toSubmodule
  abelian a b := zero_on_cartan H D a.property b.property
  ad := A.act

omit [FiniteDimensional k L] in
include D in
theorem fixes_roots {g : G} (hg : ∀ x : H, A.act g x = x)
    {α : H → k} {x : L} (hx : x ∈ rootSpace H α) : A.act g x ∈ rootSpace H α := by
  apply weightSpace_le_genWeightSpace L α
  rw [mem_weightSpace]
  intro t
  change ⁅(t:L),A.act g x⁆ = _
  rw [← hg t,← LieEquiv.map_lie,D hx t,equiv_smul]

end Adjoint

namespace Chamber
variable (C : Chamber H)

def Respects (g : G) := ∀ y ∈ C.b, A.act g y - y ∈ C.pos

theorem maps_b {g : G} (hg : C.Respects A g) {y : L} (hy : y ∈ C.b) :
    A.act g y ∈ C.b := by
  have hh := C.b.add_mem (C.pos_le (hg y hy)) hy
  rwa [sub_add_cancel] at hh

variable [FiniteDimensional k L]

/-- This subgroup stabilizes b and acts trivially on its Cartan
quotient. Both conditions are captured by the difference in n. -/
def subgroup : Subgroup G where
  carrier := {g | C.Respects A g}
  one_mem' := by
    intro y _
    rw [A.one,sub_self]
    exact C.pos.zero_mem
  mul_mem' := by
    intro g f hg hf y hy
    change C.Respects A g at hg
    change C.Respects A f at hf
    rw [A.mul]
    simpa only [sub_add_sub_cancel] using
      C.pos.add_mem (hg _ (C.maps_b A hf hy)) (hf _ hy)
  inv_mem' := by
    intro g hg y hy
    change C.Respects A g at hg
    have hs : ∀ x ∈ C.up, A.act g x ∈ C.up := fun _ h => C.maps_b A hg h
    have ht := C.pos.neg_mem (hg _ (A.inverse_mem hs hy))
    rwa [A.inv',neg_sub] at ht

theorem group_iff {g : G} : g ∈ C.subgroup A ↔ C.Respects A g := Iff.rfl

theorem mem_iff {g : G} (hg : g ∈ C.subgroup A) (x : L) :
    A.act g x ∈ C.b ↔ x ∈ C.b :=
  ⟨fun hx => by simpa only [A.inv] using C.maps_b A (g := g⁻¹) ((C.subgroup A).inv_mem hg) hx,
    C.maps_b A hg⟩

theorem centralizer_le (D : Diagonal H) (g : G) (hg : ∀ x : H, A.act g x = x) :
    g ∈ C.subgroup A := by
  have pos (v : L) (hv : v ∈ C.pos) : A.act g v ∈ C.pos := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α,hα,hx⟩ := hx
      exact C.mem (p := (0 < ·)) (A.fixes_roots D hg hx) hα
    | zero => rw [equiv_zero]; exact C.pos.zero_mem
    | add _ _ _ _ hx hy => rw [equiv_add]; exact C.pos.add_mem hx hy
    | smul r _ _ hx => rw [equiv_smul]; exact C.pos.smul_mem r hx
  intro x hx
  have h : x ∈ H.toSubmodule ⊔ C.pos := by rw [← C.b_eq]; exact hx
  obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  rw [equiv_add,show A.act g a = a from hg ⟨a,ha⟩,add_sub_add_left_eq_sub]
  exact C.pos.sub_mem (pos v hv) hv

end Chamber
end
end Commuting.Flag
