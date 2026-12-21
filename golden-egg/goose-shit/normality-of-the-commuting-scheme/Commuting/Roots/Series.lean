import Commuting.Roots.Parts
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Solvability of the nonnegative subalgebra and nilpotence of
the positive subalgebra, proved using the actual derived and lower
central series in mathlib. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)

def above (r : ℚ) := C.part (r ≤ ·)

theorem above_add {a b : ℚ} {x y : L} (hx : x ∈ C.above a) (hy : y ∈ C.above b) :
    ⁅x,y⁆ ∈ C.above (a+b) :=
  C.mul (p := (a ≤ ·)) (q := (b ≤ ·)) (r := (a+b ≤ ·)) (fun _ _ => add_le_add) hx hy

theorem above_anti {a b : ℚ} (h : a ≤ b) : C.above b ≤ C.above a :=
  C.mono fun _ => le_trans h

theorem series_step {S : LieSubalgebra k L} {I J : LieIdeal k S} {U : Submodule k L}
    (h : ∀ x ∈ I, ∀ y ∈ J, ⁅(x : L),(y : L)⁆ ∈ U) :
    (⁅I,J⁆ : LieIdeal k S).toSubmodule ≤ U.comap S.incl.toLinearMap := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

variable [FiniteDimensional k L]

theorem gap : ∃ a : ℚ, 0 < a ∧ C.pos ≤ C.above a := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun α : Weight k H L => (C.grade α)⁻¹)).bddAbove
  have hp : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨_,inv_pos.mpr hp,C.le ?_⟩
  intro α x hα hx
  by_cases hn : x = 0
  · rw [hn]; exact Submodule.zero_mem _
  have hle : (C.grade α)⁻¹ ≤ max M 1 :=
    le_trans (hM ⟨⟨α,root_of_ne H hx hn⟩,rfl⟩) (le_max_left _ _)
  apply C.mem (p := ((max M 1)⁻¹ ≤ ·)) hx
  simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hα)).mpr hle

theorem ends (a : ℚ) (ha : 0 < a) : ∃ i : ℕ, C.above ((i+1:ℕ)*a) = ⊥ := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun α : Weight k H L => C.grade α)).bddAbove
  obtain ⟨i,hi⟩ := exists_nat_gt (M/a)
  have h : M < (i+1:ℕ)*a := (div_lt_iff₀ ha).mp
    (lt_trans hi (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
  refine ⟨i,bot_unique (C.le ?_)⟩
  intro α x hα hx
  rw [Submodule.mem_bot]
  by_contra hn
  exact (not_lt.mpr (hM ⟨⟨α,root_of_ne H hx hn⟩,rfl⟩)) (lt_of_lt_of_le h hα)

omit [FiniteDimensional k L] in
theorem lower_bound {a : ℚ} (h : C.pos ≤ C.above a) (i : ℕ) :
    (lowerCentralSeries k C.n C.n i).toSubmodule ≤
      (C.above ((i+1:ℕ)*a)).comap C.n.incl.toLinearMap := by
  induction i with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,one_mul]
    exact fun x _ => h x.property
  | succ i ih =>
    rw [lowerCentralSeries_succ]
    refine series_step ?_
    intro x _ y hy
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact C.above_add (h x.property) (ih hy)

theorem nilpotent : LieRing.IsNilpotent C.n := by
  obtain ⟨a,ha,h⟩ := C.gap
  obtain ⟨i,hi⟩ := C.ends a ha
  refine (LieModule.isNilpotent_iff k C.n C.n).mpr ⟨i,bot_unique ?_⟩
  intro x hx
  have h' := C.lower_bound h i hx
  rw [hi,Submodule.mem_comap,Submodule.mem_bot] at h'
  exact (LieSubmodule.mem_bot _).mpr (Subtype.ext h')

theorem derived_bound (D : Diagonal H) {a : ℚ} (ha : 0 < a) (h : C.pos ≤ C.above a)
    (i : ℕ) : (derivedSeries k C.b (i+1)).toSubmodule ≤
      (C.above ((i+1:ℕ)*a)).comap C.b.incl.toLinearMap := by
  induction i with
  | zero =>
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ]
    simp only [Nat.zero_add,Nat.cast_one,one_mul]
    exact series_step fun x _ y _ => h (C.commutator D x.property y.property)
  | succ i ih =>
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ]
    refine series_step ?_
    intro x hx y hy
    have h₀ : a ≤ (i+1:ℕ)*a := le_mul_of_one_le_left ha.le (Nat.one_le_cast.mpr (Nat.succ_pos _))
    rw [Nat.cast_succ,add_mul,one_mul]
    exact C.above_add (ih hx) (C.above_anti h₀ (ih hy))

theorem solvable (D : Diagonal H) : IsSolvable C.b := by
  obtain ⟨a,ha,h⟩ := C.gap
  obtain ⟨i,hi⟩ := C.ends a ha
  refine (isSolvable_iff k C.b).mpr ⟨i+1,bot_unique ?_⟩
  intro x hx
  have h' := C.derived_bound D ha h i hx
  rw [hi,Submodule.mem_comap,Submodule.mem_bot] at h'
  exact (LieSubmodule.mem_bot _).mpr (Subtype.ext h')

end
end Commuting.Flag.Chamber
