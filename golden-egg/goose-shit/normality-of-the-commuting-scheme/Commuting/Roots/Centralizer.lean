import Commuting.Roots.Adjoint
import Commuting.Roots.Borel
import Commuting.Roots.Regular

/-! If a conjugate of a regular Cartan element belongs to a Borel,
its centralizer is contained in that Borel. The projecting Cartan map
is then a linear isomorphism. The proof works with a nondegenerate
invariant form and allows a centre. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]

def Invariant (F : L ≃ₗ[k] Dual k L) :=
  ∀ a x y : L, F ⁅a,x⁆ y + F x ⁅a,y⁆ = 0

theorem trace_invariant (k L V : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [FiniteDimensional k L] [FiniteDimensional k V]
    (nd : (traceForm k L V).Nondegenerate) : Invariant ((traceForm k L V).toDual nd) := by
  intro a x y
  change traceForm k L V ⁅a,x⁆ y + traceForm k L V x ⁅a,y⁆ = 0
  rw [traceForm_apply_lie_apply',neg_add_cancel]

theorem killing_invariant (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [IsKilling k L] : Invariant (killingDual k L) :=
  trace_invariant k L L _

theorem surj (g : L ≃ₗ⁅k⁆ L) : Function.Surjective g := g.surjective
theorem inj (g : L ≃ₗ⁅k⁆ L) : Function.Injective g := g.injective
theorem equiv_add (g : L ≃ₗ⁅k⁆ L) (x y : L) : g (x+y) = g x + g y :=
  map_add g.toLinearEquiv x y
theorem equiv_smul (g : L ≃ₗ⁅k⁆ L) (a : k) (x : L) : g (a • x) = a • g x :=
  map_smul g.toLinearEquiv a x
theorem equiv_zero (g : L ≃ₗ⁅k⁆ L) : g 0 = 0 := map_zero g.toLinearEquiv
theorem equiv_zero_iff (g : L ≃ₗ⁅k⁆ L) {x : L} : g x = 0 ↔ x = 0 :=
  map_eq_zero_iff g.toLinearEquiv g.toLinearEquiv.injective

variable [FiniteDimensional k L] [IsTriangularizable k H L]
    (D : Diagonal H) (g : L ≃ₗ⁅k⁆ L)

include D in
theorem moved_centralizer (h : H) (reg : Regular H h) (z : L) :
    ⁅g h,z⁆ = 0 ↔ ∃ x : H, g x = z := by
  obtain ⟨y,rfl⟩ := surj g z
  rw [← g.map_lie,equiv_zero_iff g,centralizer D h reg]
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,hx⟩ => inj g hx ▸ x.property⟩

include D in
theorem moved_zero (t : H) (hn : _root_.IsNilpotent (ad k L (g t))) (z : L) :
    ⁅g t,z⁆ = 0 := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨y,rfl⟩ := surj g z
  have hy : y ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  induction hy using LieSubmodule.iSup_induction' with
  | zero => simp [equiv_zero]
  | add _ _ _ _ hx hy => rw [equiv_add,lie_add,hx,hy,zero_add]
  | mem α x hx =>
    have hi : ad k L (g t) (g x) = α t • g x := by
      rw [ad_apply,← g.map_lie,D hx t,equiv_smul]
    have hp (i : ℕ) : ((ad k L (g t))^i) (g x) = (α t)^i • g x := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hi,smul_smul,pow_succ]
    have hz : (α t)^m • g x = 0 := by rw [← hp,hm,LinearMap.zero_apply]
    rw [← ad_apply (R := k),hi]
    rcases smul_eq_zero.mp hz with h|h
    · rw [show α t = 0 from by by_contra hn; exact pow_ne_zero m hn h,zero_smul]
    · rw [h,smul_zero]

namespace Chamber
variable (C : Chamber H) {F : L ≃ₗ[k] Dual k L} (inv : Invariant F)
    (h : H) (reg : Regular H h) (mem : g h ∈ C.b)

include D inv reg in
theorem moved_disjoint (x : H) (hx : g x ∈ C.pos) : g x = 0 := by
  have hh : g x ∈ H := (centralizer D h reg _).mp (by
    rw [← lie_skew,moved_zero D g x (C.nil_ad hx),neg_zero])
  exact Submodule.disjoint_def.mp (C.disjoint (rootPairing_of_invariance D F inv)) _ hh hx

def onPos (a : C.b) : C.pos →ₗ[k] C.pos where
  toFun y := ⟨⁅(a:L),(y:L)⁆,C.ideal a.property y.property⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' r _ := Subtype.ext (lie_smul r _ _)

include D inv reg in
theorem pos_iso : Function.Bijective (C.onPos ⟨g h,mem⟩) := by
  suffices e : Function.Injective (C.onPos ⟨g h,mem⟩) from
    ⟨e,LinearMap.injective_iff_surjective.mp e⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro y hy
  have hh : ⁅g h,(y:L)⁆ = 0 := congrArg Subtype.val hy
  obtain ⟨x,hx⟩ := (moved_centralizer D g h reg _).mp hh
  exact Subtype.ext (hx.symm.trans (C.moved_disjoint D g inv h reg x (hx.symm ▸ y.property)))

include D inv reg mem in
theorem contains (z : L) (hz : ⁅g h,z⁆ = 0) : z ∈ C.b := by
  apply (C.mem_b_iff (rootPairing_of_invariance D F inv)).mpr
  intro x hx
  obtain ⟨y,hy⟩ := (C.pos_iso D g inv h reg mem).2 ⟨x,hx⟩
  have he : ⁅g h,(y:L)⁆ = x := congrArg Subtype.val hy
  have q := inv (g h) y z
  rwa [he,hz,map_zero,add_zero] at q

include D inv reg mem in
theorem contains_cartan (x : H) : g x ∈ C.b :=
  C.contains D g inv h reg mem _ ((moved_centralizer D g h reg _).mpr ⟨x,rfl⟩)

def intoB : H →ₗ[k] C.b where
  toFun x := ⟨g x,C.contains_cartan D g inv h reg mem x⟩
  map_add' x y := Subtype.ext (equiv_add g x y)
  map_smul' r x := Subtype.ext (equiv_smul g r x)

def moved : H →ₗ[k] H :=
  (C.project (rootPairing_of_invariance D F inv)).comp (C.intoB D g inv h reg mem)

theorem moved_bijective : Function.Bijective (C.moved D g inv h reg mem) := by
  suffices e : Function.Injective (C.moved D g inv h reg mem) from
    ⟨e,LinearMap.injective_iff_surjective.mp e⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  change C.project (rootPairing_of_invariance D F inv) (C.intoB D g inv h reg mem x) = 0 at hx
  rw [← LinearMap.mem_ker,ker,range_ofN] at hx
  exact Subtype.ext ((equiv_zero_iff g).mp (C.moved_disjoint D g inv h reg x hx))

end Chamber
end
end Commuting.Flag
