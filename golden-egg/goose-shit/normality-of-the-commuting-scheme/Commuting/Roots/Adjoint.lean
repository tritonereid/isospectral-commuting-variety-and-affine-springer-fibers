import Commuting.Roots.Series

/-! Raising weights on the entire Lie algebra, not only in the
positive part. This gives the exponentials used to move Cartans. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    [FiniteDimensional k L] [IsTriangularizable k H L]

theorem bottom_bound : ∃ b : ℚ, C.above b = ⊤ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun α : Weight k H L => C.grade α)).bddBelow
  refine ⟨b,top_unique ?_⟩
  intro x hx
  clear hx
  have hx : x ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  induction hx using LieSubmodule.iSup_induction' with
  | mem α x hx =>
    by_cases hn : x = 0
    · rw [hn]; exact Submodule.zero_mem _
    exact C.mem (p := (b ≤ ·)) hx (hb ⟨⟨α,root_of_ne H hx hn⟩,rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy

omit [FiniteDimensional k L] [IsTriangularizable k H L] in
theorem lower_module {a b : ℚ} (h : C.pos ≤ C.above a) (hb : C.above b = ⊤) (i : ℕ) :
    (lowerCentralSeries k C.n L i).toSubmodule ≤ C.above (b+i*a) := by
  induction i with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero,hb,le_top]
  | succ i ih =>
    rw [lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.mpr ?_
    rintro z ⟨x,_,y,hy,rfl⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_comm]
    exact C.above_add (h x.property) (ih hy)

theorem nil_module : LieModule.IsNilpotent C.n L := by
  obtain ⟨a,ha,h⟩ := C.gap
  obtain ⟨b,hb⟩ := C.bottom_bound
  obtain ⟨i,hi⟩ := C.ends a ha
  obtain ⟨j,hj⟩ := exists_nat_gt (((i+1:ℕ)*a-b)/a)
  have hle : (i+1:ℕ)*a ≤ b + j*a := by
    rw [add_comm b]
    exact (sub_lt_iff_lt_add.mp ((div_lt_iff₀ ha).mp hj)).le
  have h₁ := le_trans (C.lower_module h hb j) (C.above_anti hle)
  rw [hi] at h₁
  exact (LieModule.isNilpotent_iff k C.n L).mpr ⟨j,bot_unique h₁⟩

theorem nil_ad {x : L} (hx : x ∈ C.pos) : _root_.IsNilpotent (ad k L x) := by
  letI := C.nil_module
  exact isNilpotent_toEnd_of_isNilpotent k C.n L ⟨x,hx⟩

end
end Commuting.Flag.Chamber
