import Commuting.Exterior

namespace Commuting.Exterior
open ExteriorAlgebra
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem above_rank {α : Type*} [Fintype α] (b : Module.Basis α R M) {n : ℕ}
    (hn : Fintype.card α < n) : (⋀[R]^n M) = ⊥ := by
  have hz : (ιMulti R n (M := M)) = 0 := by
    apply b.ext_alternating
    intro v hv
    have h := Fintype.card_le_of_injective v hv
    rw [Fintype.card_fin] at h
    exact (hn.not_ge h).elim
  rw [← ιMulti_span_fixedDegree,hz]
  apply bot_unique
  rw [Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  exact zero_mem _

variable (d : Module.Dual R M)
theorem leibniz {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M)
    (y : ExteriorAlgebra R M) :
    contraction d (x*y) = contraction d x * y + (-1 : R)^n • (x * contraction d y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, show contraction d (algebraMap R _ r) = 0 from
      CliffordAlgebra.contractLeft_algebraMap _ d r, zero_mul, zero_add, pow_zero, one_smul,
      Algebra.smul_def]
  | add x z i _ _ hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, add_mul, add_mul, smul_add, add_add_add_comm]
  | mem_mul m hm i z _ ih =>
    obtain ⟨m,rfl⟩ := hm
    rw [mul_assoc,generator,ih,mul_add,generator,sub_mul,smul_mul_assoc,
      pow_succ, mul_neg_one, neg_smul, mul_assoc,mul_assoc,mul_smul_comm,
      sub_add_eq_sub_sub, sub_eq_add_neg]

theorem pairing_closed {α : Type*} [Fintype α] (b : Module.Basis α R M)
    {i j : ℕ} (h : i+j = Fintype.card α + 1)
    {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) :
    contraction d x * y + (-1 : R)^i • (x * contraction d y) = 0 := by
  have hxy : x*y ∈ ⋀[R]^(i+j) M := by
    rw [exteriorPower,pow_add]
    exact Submodule.mul_mem_mul hx hy
  rw [above_rank b (by omega : Fintype.card α < i+j), Submodule.mem_bot] at hxy
  rw [← leibniz d hx, hxy, map_zero]
end
end Commuting.Exterior
