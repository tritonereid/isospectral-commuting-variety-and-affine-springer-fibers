import Commuting.Roots.Orthogonal
import Commuting.Roots.Series
import Commuting.Roots.SolvableTrace

/-! Maximal solvability. The proof uses the identification with
the cotangent space and Lie's theorem for arbitrary solvable overgroups. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    [FiniteDimensional k L] [IsTriangularizable k H L]
    {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)

include B in
theorem mem_b_iff {z : L} : z ∈ C.b ↔ ∀ x ∈ C.pos, F x z = 0 := by
  refine ⟨fun hz _ hx => C.annihilates B hx hz,fun h => ?_⟩
  by_contra hz
  have h₁ : C.up.mkQ z ∉ (⊥ : Submodule k (L ⧸ C.up)) :=
    fun he => hz ((Submodule.Quotient.mk_eq_zero C.up).mp he)
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h₁ inferInstance
  obtain ⟨x,rfl⟩ := (C.cotangent B).surjective f
  exact hf ((C.cotangent_apply B x z).trans (h _ x.property))

include B in
theorem maximal_of_form (D : Diagonal H) (S : LieSubalgebra k L)
    (iso : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F ⁅x,y⁆ z = 0)
    (hS : C.b ≤ S) : S = C.b := by
  refine le_antisymm ?_ hS
  intro z hz
  apply (C.mem_b_iff B).mpr
  intro x hx
  rw [← C.derived D] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,w,hw,rfl⟩ := hx
    exact iso _ (hS hy) _ (hS hw) _ hz
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hx => simp [hx]

variable [CharZero k] [IsAlgClosed k]

/-- A faithful trace form can also be used for reductive algebras
when it is nondegenerate and the Cartan diagonalizes. -/
theorem borel_of_trace (D : Diagonal H) (V : Type*) [AddCommGroup V] [Module k V]
    [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V]
    (nd : (traceForm k L V).Nondegenerate) :
    IsSolvable C.b ∧ ∀ (S : LieSubalgebra k L), IsSolvable S → C.b ≤ S → S = C.b := by
  refine ⟨C.solvable D,?_⟩
  intro S hS h
  have ortho : RootPairing H ((traceForm k L V).toDual nd) := by
    apply rootPairing_of_invariance D
    intro a x y
    change traceForm k L V ⁅a,x⁆ y + traceForm k L V x ⁅a,y⁆ = 0
    rw [traceForm_apply_lie_apply',neg_add_cancel]
  apply C.maximal_of_form ortho D S _ h
  intro x hx y hy z hz
  exact Trace.zero k V (⟨x,hx⟩ : S) ⟨y,hy⟩ ⟨z,hz⟩

/-- Over an algebraically closed field of characteristic zero, the
subalgebra defined from a chamber of a semisimple Lie algebra is Borel. -/
theorem borel [IsKilling k L] :
    IsSolvable C.b ∧ ∀ (S : LieSubalgebra k L), IsSolvable S → C.b ≤ S → S = C.b := by
  refine ⟨C.solvable (killing_diagonal H),?_⟩
  intro S hS h
  apply C.maximal_of_form rootPairing_killing (killing_diagonal H) S _ h
  exact fun _ hx _ hy _ hz => solvable_orthogonal S hx hy hz

end
end Commuting.Flag.Chamber
