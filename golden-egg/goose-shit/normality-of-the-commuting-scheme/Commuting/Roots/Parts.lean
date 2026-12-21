import Commuting.Roots.Chamber

/-! Positive and nonnegative root spaces, including the bracket
identification of the nilpotent part. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module Submodule
noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)

def part (p : ℚ → Prop) : Submodule k L :=
  Submodule.span k {x | ∃ α : H → k, p (C.grade α) ∧ x ∈ rootSpace H α}

abbrev pos := C.part (0 < ·)
abbrev neg := C.part (· < 0)
abbrev up := C.part (0 ≤ ·)
abbrev low := C.part (· ≤ 0)

theorem mem {α : H → k} {p : ℚ → Prop} {x : L} (hx : x ∈ rootSpace H α)
    (hp : p (C.grade α)) : x ∈ C.part p :=
  Submodule.subset_span ⟨α,hp,hx⟩

theorem le {p : ℚ → Prop} {U : Submodule k L}
    (h : ∀ (α : H → k) (x : L), p (C.grade α) → x ∈ rootSpace H α → x ∈ U) :
    C.part p ≤ U := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨α,hα,hx⟩
  exact h α x hα hx

theorem mono {p q : ℚ → Prop} (h : ∀ a, p a → q a) : C.part p ≤ C.part q :=
  C.le fun _ _ hp hx => C.mem hx (h _ hp)

theorem pos_le : C.pos ≤ C.up := C.mono fun _ => le_of_lt
theorem neg_le : C.neg ≤ C.low := C.mono fun _ => le_of_lt

theorem bracket {p q : ℚ → Prop} {U : Submodule k L}
    (h : ∀ (α β : H → k) (x y : L), p (C.grade α) → q (C.grade β) →
      x ∈ rootSpace H α → y ∈ rootSpace H β → ⁅x,y⁆ ∈ U)
    {x y : L} (hx : x ∈ C.part p) (hy : y ∈ C.part q) : ⁅x,y⁆ ∈ U := by
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨α,hα,hx⟩ := hx
    obtain ⟨β,hβ,hy⟩ := hy
    exact h α β x y hα hβ hx hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => rw [add_lie]; exact U.add_mem hx hy
  | add_right _ _ _ _ _ _ hx hy => rw [lie_add]; exact U.add_mem hx hy
  | smul_left r _ _ _ _ hx => rw [smul_lie]; exact U.smul_mem r hx
  | smul_right r _ _ _ _ hx => rw [lie_smul]; exact U.smul_mem r hx

theorem mul {p q r : ℚ → Prop} (h : ∀ a b, p a → q b → r (a+b))
    {x y : L} (hx : x ∈ C.part p) (hy : y ∈ C.part q) : ⁅x,y⁆ ∈ C.part r := by
  refine C.bracket ?_ hx hy
  intro α β x y hα hβ hx hy
  have hm : ⁅x,y⁆ ∈ rootSpace H (α+β) :=
    mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace k L H L α β hx hy
  exact C.mem hm (by rw [map_add]; exact h _ _ hα hβ)

def b : LieSubalgebra k L :=
  ⟨C.up,fun hx hy => C.mul (p := (0 ≤ ·)) (q := (0 ≤ ·)) (r := (0 ≤ ·))
    (fun _ _ => add_nonneg) hx hy⟩

def n : LieSubalgebra k L :=
  ⟨C.pos,fun hx hy => C.mul (p := (0 < ·)) (q := (0 < ·)) (r := (0 < ·))
    (fun _ _ => add_pos) hx hy⟩

theorem ideal {x y : L} (hx : x ∈ C.b) (hy : y ∈ C.n) : ⁅x,y⁆ ∈ C.n :=
  C.mul (p := (0 ≤ ·)) (q := (0 < ·)) (r := (0 < ·))
    (fun _ _ => add_pos_of_nonneg_of_pos) hx hy

variable [FiniteDimensional k L]

theorem cartan_le : H ≤ C.b := by
  intro x hx
  have h : x ∈ rootSpace H 0 := by rw [rootSpace_zero_eq]; exact hx
  exact C.mem (p := (0 ≤ ·)) h (by rw [map_zero])

theorem weight_zero {α : H → k} {x : L} (hx : x ∈ rootSpace H α)
    (hα : C.grade α = 0) : x ∈ H := by
  by_cases hn : x = 0
  · exact hn.symm ▸ H.zero_mem
  have hz : α = 0 := by
    by_contra h
    exact C.separates ⟨⟨α,root_of_ne H hx hn⟩,h⟩ hα
  rw [hz,rootSpace_zero_eq] at hx
  exact hx

theorem b_eq : C.b.toSubmodule = H.toSubmodule ⊔ C.pos := by
  refine le_antisymm ?_ (sup_le (show H.toSubmodule ≤ C.up from C.cartan_le) C.pos_le)
  change C.up ≤ _
  apply C.le
  intro α x hα hx
  rcases eq_or_lt_of_le hα with he|hp
  · exact Submodule.mem_sup_left (C.weight_zero hx he.symm)
  · exact Submodule.mem_sup_right (C.mem hx hp)

theorem commutator (D : Diagonal H) {x y : L} (hx : x ∈ C.b) (hy : y ∈ C.b) :
    ⁅x,y⁆ ∈ C.pos := by
  refine C.bracket (p := (0 ≤ ·)) (q := (0 ≤ ·)) ?_ hx hy
  intro α β x y hα hβ hx hy
  by_cases hp : 0 < C.grade α + C.grade β
  · have hm : ⁅x,y⁆ ∈ rootSpace H (α+β) :=
      mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace k L H L α β hx hy
    exact C.mem (p := (0 < ·)) hm (by rwa [map_add])
  have h0 := le_antisymm (not_lt.mp hp) (add_nonneg hα hβ)
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg hα hβ).mp h0
  rw [zero_on_cartan H D (C.weight_zero hx ha) (C.weight_zero hy hb)]
  exact C.pos.zero_mem

theorem derived (D : Diagonal H) :
    Submodule.span k {z : L | ∃ x ∈ C.b, ∃ y ∈ C.b, ⁅x,y⁆ = z} = C.pos := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact C.commutator D hx hy
  · apply C.le
    intro α x hα hx
    have hn : α ≠ 0 := fun e => hα.ne' (by rw [e,map_zero])
    obtain ⟨h,hh⟩ := Function.ne_iff.mp hn
    change α h ≠ 0 at hh
    refine Submodule.subset_span ⟨h,C.cartan_le h.property,(α h)⁻¹ • x,
      C.b.smul_mem _ (C.pos_le (C.mem hx hα)),?_⟩
    rw [lie_smul,D hx h,inv_smul_smul₀ hh]

variable [IsTriangularizable k H L]
theorem sup_top {p q : ℚ → Prop} (h : ∀ a, p a ∨ q a) : C.part p ⊔ C.part q = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  have hx : x ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  induction hx using LieSubmodule.iSup_induction' with
  | mem α x hx =>
    rcases h (C.grade α) with hp|hq
    · exact Submodule.mem_sup_left (C.mem hx hp)
    · exact Submodule.mem_sup_right (C.mem hx hq)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy

theorem up_neg : C.up ⊔ C.neg = ⊤ := C.sup_top fun _ => le_or_gt _ _
theorem pos_low : C.pos ⊔ C.low = ⊤ := C.sup_top fun _ => lt_or_ge _ _

end
end Commuting.Flag.Chamber
