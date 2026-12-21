import Commuting.Leibniz

namespace Commuting.Exterior
open ExteriorAlgebra
noncomputable section
universe u
variable {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
  (a : T →ₗ[R] M)

/-- Products with at least j factors in the Cartan dual. -/
def J (j : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  (Submodule.map (ι R) (LinearMap.range a)) ^ j * ⊤

theorem J_zero : J a 0 = ⊤ := by rw [J,pow_zero,one_mul]

theorem J_succ (j : ℕ) :
    J a (j+1) = (Submodule.map (ι R) (LinearMap.range a)) * J a j := by
  rw [J,J,pow_succ',mul_assoc]

theorem J_ends {α : Type*} [Fintype α] (b : Module.Basis α R T)
    (j : ℕ) (h : Fintype.card α < j) : J a j = ⊥ := by
  rw [J, ← ι_range_map_map, ← Submodule.map_pow, ← exteriorPower,
    above_rank b h, Submodule.map_bot, Submodule.bot_mul]

theorem J_descending (j : ℕ) : J a (j+1) ≤ J a j := by
  induction j with
  | zero => rw [J_zero]; exact le_top
  | succ j ih =>
    rw [J_succ a (j+1)]
    exact (mul_le_mul_left' ih _).trans_eq (J_succ a j).symm

theorem J_stable (d : Module.Dual R M) (h : ∀ t, d (a t) = 0) (j : ℕ)
    {x : ExteriorAlgebra R M} (hx : x ∈ J a j) : contraction d x ∈ J a j := by
  induction j generalizing x with
  | zero => rw [J_zero]; trivial
  | succ j ih =>
    rw [J_succ] at hx ⊢
    refine Submodule.mul_induction_on (C := fun x => contraction d x ∈
      (Submodule.map (ι R) (LinearMap.range a)) * J a j) hx ?_ ?_
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ y hy
      rw [generator,h,zero_smul,zero_sub]
      exact neg_mem (Submodule.mul_mem_mul ⟨_,⟨t,rfl⟩,rfl⟩ (ih hy))
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem generator_mem (t : T) (y : ExteriorAlgebra R M) :
    ι R (a t) * y ∈ J a 1 := by
  rw [J,pow_one]
  exact Submodule.mul_mem_mul ⟨_,⟨t,rfl⟩,rfl⟩ Submodule.mem_top

theorem right_mul {x : ExteriorAlgebra R M} (hx : x ∈ J a 1)
    (y : ExteriorAlgebra R M) : x*y ∈ J a 1 := by
  rw [J,pow_one] at hx
  refine Submodule.mul_induction_on (C := fun x => x*y ∈ J a 1) hx ?_ ?_
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ z _
    rw [mul_assoc]
    exact generator_mem _ _ _
  · intro x z hx hz
    rw [add_mul]; exact add_mem hx hz

theorem left_mul (x : ExteriorAlgebra R M) {y : ExteriorAlgebra R M} (hy : y ∈ J a 1) :
    x*y ∈ J a 1 := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap r => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hy
  | add x z hx hz => rw [add_mul]; exact add_mem (hx hy) (hz hy)
  | mul x z hx hz => rw [mul_assoc]; exact hx (hz hy)
  | ι m =>
    rw [J,pow_one] at hy
    refine Submodule.mul_induction_on (C := fun y => ι R m*y ∈ J a 1) hy ?_ ?_
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ z _
      rw [← mul_assoc,eq_neg_of_add_eq_zero_left (ι_add_mul_swap m (a t)),neg_mul,mul_assoc]
      exact neg_mem (generator_mem _ _ _)
    · intro x z hx hz
      rw [mul_add]; exact add_mem hx hz

variable (p : M →ₗ[R] N) (exact : LinearMap.range a = LinearMap.ker p)
include exact in
theorem kernel_eq (s : N →ₗ[R] M) (hs : Function.RightInverse s p) :
    LinearMap.ker (ExteriorAlgebra.map p).toLinearMap = J a 1 := by
  apply le_antisymm
  · have aux (x : ExteriorAlgebra R M) :
        x - ExteriorAlgebra.map s (ExteriorAlgebra.map p x) ∈ J a 1 := by
      induction x using ExteriorAlgebra.induction with
      | algebraMap r => simp
      | ι m =>
        rw [map_apply_ι,map_apply_ι,← map_sub]
        have hm : m - s (p m) ∈ LinearMap.range a := by
          rw [exact,LinearMap.mem_ker,map_sub,hs,sub_self]
        obtain ⟨t,ht⟩ := hm
        rw [← ht,← mul_one (ι R (a t))]
        exact generator_mem _ _ _
      | add x y hx hy =>
        rw [map_add,map_add,add_sub_add_comm]
        exact add_mem hx hy
      | mul x y hx hy =>
        rw [map_mul,map_mul,← sub_add_sub_cancel (x*y) (ExteriorAlgebra.map s
          (ExteriorAlgebra.map p x)*y),← sub_mul,← mul_sub]
        exact add_mem (right_mul a hx _) (left_mul a _ hy)
    intro x hx
    change ExteriorAlgebra.map p x = 0 at hx
    simpa [hx] using aux x
  · rw [J,pow_one]
    intro x hx
    change ExteriorAlgebra.map p x = 0
    refine Submodule.mul_induction_on (C := fun z => ExteriorAlgebra.map p z = 0) hx ?_ ?_
    · rintro _ ⟨m,hm,rfl⟩ y _
      rw [exact,SetLike.mem_coe,LinearMap.mem_ker] at hm
      rw [map_mul,map_apply_ι,hm,map_zero,zero_mul]
    · intro x y hx hy
      rw [map_add,hx,hy,add_zero]

theorem extra_factor (j : ℕ) {x y : ExteriorAlgebra R M}
    (hx : x ∈ Submodule.map (ι R) (LinearMap.range a) ^ j) (hy : y ∈ J a 1) :
    x*y ∈ J a (j+1) := by
  rw [J,pow_succ,mul_assoc]
  rw [J,pow_one] at hy
  exact Submodule.mul_mem_mul hx hy

include exact in
theorem independent_of_splitting (s t : N →ₗ[R] M) (hs : Function.RightInverse s p)
    (ht : Function.RightInverse t p) (j : ℕ) (v : ⋀[R]^j T) (y : ExteriorAlgebra R N) :
    ExteriorAlgebra.map a v * ExteriorAlgebra.map s y -
    ExteriorAlgebra.map a v * ExteriorAlgebra.map t y ∈ J a (j+1) := by
  rw [← mul_sub]
  apply extra_factor
  · rw [← ι_range_map_map,← Submodule.map_pow]
    exact ⟨v,v.property,rfl⟩
  · rw [← kernel_eq a p exact s hs, LinearMap.mem_ker]
    have comp (u : N →ₗ[R] M) (hu : Function.RightInverse u p) :
        (ExteriorAlgebra.map p).comp (ExteriorAlgebra.map u) = AlgHom.id R _ := by
      ext m
      simp [hu m]
    rw [map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun (comp s hs) y).trans (DFunLike.congr_fun (comp t ht) y).symm
end
end Commuting.Exterior
