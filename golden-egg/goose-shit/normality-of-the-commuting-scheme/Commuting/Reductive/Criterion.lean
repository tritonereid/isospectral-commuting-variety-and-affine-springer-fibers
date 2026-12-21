import Commuting.Reductive.Derivation
import Commuting.Roots.SolvableTrace
import Mathlib.Algebra.Lie.Engel

/-! Cartan's solvability criterion and the converse of the Killing
criterion over an algebraically closed field of characteristic zero. -/
namespace Commuting.Cartan
open Module LinearMap LieAlgebra LieModule
noncomputable section
variable {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L]

variable (k L) in
def Orthogonal : Prop :=
  ∀ x y z : L, killingForm k L ⁅x,y⁆ z = 0

variable (h : Orthogonal k L)

include h in
theorem derived_nilpotent (x : L) (hx : x ∈ derivedSeries k L 1) :
    _root_.IsNilpotent (ad k L x) := by
  apply nilpotent
  intro φ
  generalize hz : x = z at hx
  suffices he : trace k L (twist (ad k L x) φ ∘ₗ ad k L z) = 0 from hz.symm ▸ he
  clear hz
  change z ∈ ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ at hx
  rw [← LieSubmodule.mem_toSubmodule,LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,_,b,_,rfl⟩ := hz
    rw [trace_lie]
    obtain ⟨y,hy⟩ := twist_range φ (ad k L x) a
    rw [← hy,ad_apply]
    exact h x y b
  | zero => simp
  | add a b _ _ ha hb => rw [LieHom.map_add,LinearMap.comp_add,map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [LieHom.map_smul,LinearMap.comp_smul,map_smul,ha,smul_zero]

include h in
theorem solvable : IsSolvable L := by
  let I := derivedSeries k L 1
  haveI hi : LieRing.IsNilpotent I := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := k)).mpr
    intro x
    exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (LieIdeal.toLieSubalgebra k L I)
      (x := x) (derived_nilpotent h x x.property)
  obtain ⟨m,hm⟩ := IsSolvable.solvable k I
  apply IsSolvable.mk (R := k) (k := m+1)
  rw [derivedSeries_def,derivedSeriesOfIdeal_add]
  exact (LieIdeal.derivedSeries_eq_bot_iff I m).mp hm

variable (k L)

theorem criterion : IsSolvable L ↔ Orthogonal k L :=
  ⟨fun _ x y z => Flag.Trace.zero k L x y z,fun h => solvable h⟩

theorem killing_radical : LieIdeal.killingCompl k L ⊤ ≤ radical k L := by
  let I := LieIdeal.killingCompl k L ⊤
  apply (LieAlgebra.LieIdeal.solvable_iff_le_radical k L I).mp
  apply (criterion k I).mpr
  intro x y z
  rw [LieIdeal.killingForm_eq k L I]
  exact (LieIdeal.mem_killingCompl k L ⊤).mp z.property (⁅x,y⁆ : I) (LieSubmodule.mem_top _)

theorem nondegenerate [HasTrivialRadical k L] : IsKilling k L where
  killingCompl_top_eq_bot := eq_bot_iff.mpr ((killing_radical k L).trans (by rw [radical_eq_bot]))

theorem killing_iff : IsKilling k L ↔ HasTrivialRadical k L :=
  ⟨fun _ => inferInstance,fun _ => nondegenerate k L⟩

end
end Commuting.Cartan
