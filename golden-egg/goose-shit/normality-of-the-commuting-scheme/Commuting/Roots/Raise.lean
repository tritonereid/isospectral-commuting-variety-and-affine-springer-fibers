import Commuting.Roots.Exponential
import Commuting.Roots.Regular

/-! One elimination step inside the positive nilradical. Its
exponential does not change the Cartan component anywhere on b. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    (D : Diagonal H) (h : H) (reg : Regular H h)

include D reg in
theorem solve {r : ℚ} (hr : 0 < r) {v : L} (hv : v ∈ C.above r) :
    ∃ x ∈ C.above r, ⁅(h:L),x⁆ = v := by
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _,lie_zero _⟩
  | add _ _ _ _ hv hw =>
    obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨y,hy,rfl⟩ := hw
    exact ⟨x+y,Submodule.add_mem _ hx hy,lie_add _ _ _⟩
  | smul a _ _ hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    exact ⟨a • x,Submodule.smul_mem _ _ hx,lie_smul _ _ _⟩
  | mem v hv =>
    obtain ⟨α,hα,hv⟩ := hv
    by_cases hz : v = 0
    · exact ⟨0,Submodule.zero_mem _,(lie_zero _).trans hz.symm⟩
    have hn : α ≠ 0 := by
      intro he
      rw [he,map_zero] at hα
      exact hr.not_ge hα
    have hu : α h ≠ 0 := reg ⟨⟨α,root_of_ne H hv hz⟩,hn⟩
    exact ⟨(α h)⁻¹ • v,Submodule.smul_mem _ _ (C.mem (p := (r ≤ ·)) hv hα),
      by rw [lie_smul,D hv,inv_smul_smul₀ hu]⟩

variable [FiniteDimensional k L] [IsTriangularizable k H L] [CharZero k]

def unipotent (x : C.pos) := expAd (x:L) (C.nil_ad x.property)

theorem unipotent_residue (x : C.pos) {y : L} (hy : y ∈ C.b) :
    C.unipotent x y - y ∈ C.pos := by
  have he : ⁅(x:L),y⁆ ∈ C.pos := by
    rw [← lie_skew]
    exact C.pos.neg_mem (C.ideal hy x.property)
  have hs (z : L) (hz : z ∈ C.pos) : ⁅(x:L),z⁆ ∈ C.pos := C.n.lie_mem x.property hz
  have hm := expAd_mod (x:L) (C.nil_ad x.property) y C.pos hs (hs _ he)
  have hn := C.pos.add_mem hm he
  rwa [← sub_sub,sub_add_cancel] at hn

omit [FiniteDimensional k L] [IsTriangularizable k H L] [CharZero k] in
theorem above_pos {r : ℚ} (hr : 0 < r) : C.above r ≤ C.pos :=
  C.mono fun _ => lt_of_lt_of_le hr

include D reg in
theorem raise {r a : ℚ} (ha : 0 < a) (hr : a ≤ r) (gap : C.pos ≤ C.above a)
    {v : L} (hv : v ∈ C.above r) :
    ∃ x : C.pos, C.unipotent x ((h:L)+v) - h ∈ C.above (r+a) := by
  have hp := ha.trans_le hr
  obtain ⟨x,hx,hv'⟩ := C.solve D h reg hp hv
  let X : C.pos := ⟨x,C.above_pos hp hx⟩
  refine ⟨X,?_⟩
  have hs (z : L) (hz : z ∈ C.above (r+a)) : ⁅x,z⁆ ∈ C.above (r+a) :=
    C.above_add hx (C.above_anti (le_add_of_nonneg_left hp.le) hz)
  have hm : ⁅x,(h:L)+v⁆ ∈ C.pos := by
    rw [← lie_skew]
    exact C.pos.neg_mem (C.ideal
      (C.b.add_mem (C.cartan_le h.property) (C.pos_le (C.above_pos hp hv))) X.property)
  have hz := expAd_mod x (C.nil_ad X.property) ((h:L)+v) (C.above (r+a)) hs
    (C.above_add hx (gap hm))
  have hxv := C.above_add hx (gap (C.above_pos hp hv))
  rw [lie_add,← lie_skew x (h:L),hv',← add_assoc,add_neg_cancel_right,← sub_sub] at hz
  simpa only [sub_add_cancel] using (C.above (r+a)).add_mem hz hxv

end
end Commuting.Flag.Chamber
