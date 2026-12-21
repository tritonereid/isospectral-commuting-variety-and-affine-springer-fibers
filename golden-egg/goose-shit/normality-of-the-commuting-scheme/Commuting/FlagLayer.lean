import Commuting.ExteriorSplit

namespace Commuting.Exterior
open ExteriorAlgebra DirectSum
open scoped TensorProduct
noncomputable section
universe u
variable {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
  (a : T →ₗ[R] M)

def higher (j : ℕ) : Submodule R (J a j) :=
  (J a (j+1)).comap (J a j).subtype

/-- j-th associated graded piece of the Cartan ideal filtration. -/
abbrev Layer (j : ℕ) := (J a j) ⧸ higher a j

theorem J_form (j : ℕ) :
    J a j = Submodule.map (ExteriorAlgebra.map a).toLinearMap (⋀[R]^j T) * ⊤ := by
  rw [J,← ι_range_map_map,← Submodule.map_pow]

theorem lift_mem (j : ℕ) (v : ⋀[R]^j T) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map a v.val * x ∈ J a j := by
  rw [J_form]
  exact Submodule.mul_mem_mul ⟨_,v.property,rfl⟩ Submodule.mem_top

theorem J_induction (j : ℕ) (C : ExteriorAlgebra R M → Prop)
    (gen : ∀ (v : ⋀[R]^j T) (x : ExteriorAlgebra R M), C (ExteriorAlgebra.map a v.val * x))
    (add : ∀ x y, C x → C y → C (x+y)) {x} (hx : x ∈ J a j) : C x := by
  rw [J_form] at hx
  refine Submodule.mul_induction_on (C := C) hx ?_ add
  rintro _ ⟨v,hv,rfl⟩ y _
  exact gen ⟨v,hv⟩ y

namespace Splitting
variable (D : Splitting R T N M)

theorem scan_higher (j : ℕ) {z : ExteriorAlgebra R M} (hz : z ∈ J D.a (j+1)) :
    D.scan j z = 0 := by
  refine J_induction D.a (j+1) (fun z => D.scan j z = 0) ?_
    (fun x y hx hy => by dsimp only at *; rw [map_add,hx,hy,add_zero]) hz
  intro v y
  obtain ⟨t,rfl⟩ := D.tensorIso.surjective y
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,mul_zero,map_zero]
  | add x y hx hy => rw [map_add,mul_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [D.tensorIso_pure,← mul_assoc,← map_mul]
    induction x using Decomposition.inductionOn (fun n => ⋀[R]^n T) with
    | zero => rw [mul_zero,map_zero,zero_mul,map_zero]
    | add x y hx hy => rw [mul_add,map_add,add_mul,map_add,hx,hy,add_zero]
    | @homogeneous i x =>
      have mem : v.val * x.val ∈ ⋀[R]^(j+1+i) T := SetLike.GradedMul.mul_mem v.property x.property
      rw [D.scan_pure,piece_zero (by omega : j+1+i ≠ j) mem,TensorProduct.zero_tmul]

theorem insert_mem (j : ℕ) (t : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N) :
    D.insert j t ∈ J D.a j := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | tmul x y => rw [D.insert_pure]; exact lift_mem D.a j x _

theorem remainder (j : ℕ) {z : ExteriorAlgebra R M} (hz : z ∈ J D.a j) :
    z - D.insert j (D.scan j z) ∈ J D.a (j+1) := by
  refine J_induction D.a j (fun z => z - D.insert j (D.scan j z) ∈ J D.a (j+1)) ?_ ?_ hz
  · intro v y
    let y' := ExteriorAlgebra.map D.s (ExteriorAlgebra.map D.p y)
    have mem : y - y' ∈ J D.a 1 := by
      rw [← kernel_eq D.a D.p D.exact D.s D.section_p,LinearMap.mem_ker]
      have comp : (ExteriorAlgebra.map D.p).comp (ExteriorAlgebra.map D.s) = AlgHom.id R _ := by
        ext n
        simp [D.section_p n]
      change ExteriorAlgebra.map D.p (y - y') = 0
      rw [map_sub,sub_eq_zero]
      exact (DFunLike.congr_fun comp (ExteriorAlgebra.map D.p y)).symm
    have hm : ExteriorAlgebra.map D.a v.val * (y - y') ∈ J D.a (j+1) :=
      extra_factor D.a j (by
        rw [← ι_range_map_map,← Submodule.map_pow]
        exact ⟨v.val,v.property,rfl⟩) mem
    rw [mul_sub] at hm
    have h := D.scan_higher j hm
    rw [map_sub,sub_eq_zero] at h
    rw [h]
    unfold y'
    rw [D.scan_pure,piece_eq,D.insert_pure]
    exact hm
  · intro x y hx hy
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem hx hy

def toLayer (j : ℕ) : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N →ₗ[R] Layer D.a j :=
  (higher D.a j).mkQ.comp ((D.insert j).codRestrict _ (D.insert_mem j))

def fromLayer (j : ℕ) : Layer D.a j →ₗ[R] (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N :=
  (higher D.a j).liftQ (τ₁₂ := RingHom.id R) (M₂ := (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N) ((D.scan j).comp (J D.a j).subtype)
    (fun x h => by change D.scan j x.val = 0; exact D.scan_higher j h)

/-- The actual associated-graded quotient of the dual Borel exterior
algebra. Its value on a pure tensor is given by any lift from N. -/
def layerIso (j : ℕ) : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N ≃ₗ[R] Layer D.a j where
  __ := D.toLayer j
  invFun := D.fromLayer j
  left_inv := D.scan_insert j
  right_inv := by
    intro z
    obtain ⟨x,rfl⟩ := (higher D.a j).mkQ_surjective z
    symm
    exact (Submodule.Quotient.eq (higher D.a j)).mpr (D.remainder j x.property)

theorem layerIso_apply (j : ℕ) (v : ⋀[R]^j T) (y : ExteriorAlgebra R N)
    (s' : N →ₗ[R] M) (hs : Function.RightInverse s' D.p) :
    D.layerIso j (v ⊗ₜ[R] y) =
    (higher D.a j).mkQ ⟨ExteriorAlgebra.map D.a v.val * ExteriorAlgebra.map s' y,
      lift_mem D.a j v _⟩ := by
  apply (Submodule.Quotient.eq (higher D.a j)).mpr
  change D.insert j (v ⊗ₜ[R] y) - _ ∈ J D.a (j+1)
  rw [D.insert_pure]
  exact independent_of_splitting D.a D.p D.exact D.s s' D.section_p hs j v y

end Splitting
end
end Commuting.Exterior
