import Commuting.Flags.Action
import Commuting.Roots.Raise

/-! Effective conjugacy inside the subgroup defining the flag.
Only exponentials of elements of the fixed positive subalgebra
need to be realized by group elements. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Group G]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    (A : Adjoint k L G) [FiniteDimensional k L] [IsTriangularizable k H L]

def Exponentials := ∀ x : C.pos, ∃ g : G, ∀ y, A.act g y = C.unipotent x y

variable (E : C.Exponentials A) (D : Diagonal H) (h : H) (reg : Regular H h)

include E in
theorem belongs (x : C.pos) :
    ∃ g ∈ C.subgroup A, ∀ y, A.act g y = C.unipotent x y := by
  obtain ⟨g,hg⟩ := E x
  refine ⟨g,?_,hg⟩
  intro y hy
  rw [hg]
  exact C.unipotent_residue x hy

include E D reg in
theorem conjugate {z : L} (hz : z - h ∈ C.pos) : ∃ g ∈ C.subgroup A, A.act g z = h := by
  obtain ⟨a,ha,gap⟩ := C.gap
  have step (i : ℕ) : ∃ g ∈ C.subgroup A, A.act g z - h ∈ C.above ((i+1:ℕ)*a) := by
    induction i with
    | zero => exact ⟨1,Subgroup.one_mem _,by simpa using gap hz⟩
    | succ i ih =>
      obtain ⟨g,hg,hz'⟩ := ih
      have hr : a ≤ (i+1:ℕ)*a := le_mul_of_one_le_left ha.le (Nat.one_le_cast.mpr (Nat.succ_pos _))
      obtain ⟨x,hx⟩ := C.raise D h reg ha hr gap hz'
      obtain ⟨u,hu,he⟩ := C.belongs A E x
      refine ⟨u*g,Subgroup.mul_mem _ hu hg,?_⟩
      rw [A.mul,he,Nat.cast_succ,add_mul,one_mul]
      rwa [add_sub_cancel] at hx
  obtain ⟨m,hm⟩ := C.ends a ha
  obtain ⟨g,hg,he⟩ := step m
  rw [hm,Submodule.mem_bot,sub_eq_zero] at he
  exact ⟨g,hg,he⟩

variable {F : L ≃ₗ[k] Dual k L} (inv : Invariant F)

include E D reg inv in
theorem moves_to_cartan (g : G) (hg : A.act g h ∈ C.b) :
    ∃ u ∈ C.subgroup A, ∀ x ∈ H, A.act (u*g) x ∈ H := by
  obtain ⟨x,hx⟩ := (C.moved_bijective D (A.act g) inv h reg hg).2 h
  have he : A.act g x - h ∈ C.pos := by
    let v := C.intoB D (A.act g) inv h reg hg x
    let B := rootPairing_of_invariance D F inv
    change C.project B v = h at hx
    have h₀ : v - C.ofT h ∈ LinearMap.ker (C.project B) := by
      rw [LinearMap.mem_ker,map_sub,hx,C.project_left,sub_self]
    rw [ker,range_ofN] at h₀
    exact h₀
  obtain ⟨u,hu,hu'⟩ := C.conjugate A E D h reg he
  refine ⟨u,hu,?_⟩
  intro y hy
  rw [← centralizer D h reg,A.mul,← hu',← LieEquiv.map_lie,← LieEquiv.map_lie,
    zero_on_cartan H D x.property hy,equiv_zero,equiv_zero]

end
end Commuting.Flag.Chamber
