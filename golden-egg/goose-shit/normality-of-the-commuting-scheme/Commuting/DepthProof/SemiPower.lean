import Commuting.DepthProof.Extend

/-! Exterior powers of semilinear maps over different rings. -/
namespace Commuting.Excess
open Module TensorProduct Exterior ExteriorAlgebra
noncomputable section
universe u
variable {A B M N : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {f : A →+* B} (g : M →ₛₗ[f] N)

def semiExterior : ExteriorAlgebra A M →+* ExteriorAlgebra B N := by
  letI := Algebra.compHom (ExteriorAlgebra B N) f
  let l : M →ₗ[A] ExteriorAlgebra B N := {
    toFun := fun x => ι B (g x)
    map_add' := fun x y => by rw [map_add,map_add]
    map_smul' := fun r x => by
      rw [map_smulₛₗ,map_smul,RingHom.id_apply]
      rfl }
  exact (ExteriorAlgebra.lift A ⟨l,fun _ => ι_sq_zero _⟩).toRingHom

theorem semi_ι (v : M) : semiExterior g (ι A v) = ι B (g v) := by
  letI := Algebra.compHom (ExteriorAlgebra B N) f
  unfold semiExterior
  exact ExteriorAlgebra.lift_ι_apply _ _ _ _

theorem semi_algebra (r : A) :
    semiExterior g (algebraMap A _ r) = algebraMap B _ (f r) := by
  letI := Algebra.compHom (ExteriorAlgebra B N) f
  unfold semiExterior
  exact AlgHom.commutes _ r

theorem semi_degree {p : ℕ} {x : ExteriorAlgebra A M} (hx : x ∈ ⋀[A]^p M) :
    semiExterior g x ∈ ⋀[B]^p N := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [semi_algebra,exteriorPower,pow_zero]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  | add x y _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul m hm n y hy ih =>
    obtain ⟨x,rfl⟩ := hm
    rw [map_mul,semi_ι,exteriorPower,pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

def semiPower (p : ℕ) : (⋀[A]^p M) →ₛₗ[f] (⋀[B]^p N) where
  toFun x := ⟨semiExterior g x.val,semi_degree _ x.property⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    change semiExterior g (r • x.val) = f r • semiExterior g x.val
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,semi_algebra]

theorem semi_multi (p : ℕ) (v : Fin p → M) :
    semiPower g p (exteriorPower.ιMulti A p v) = exteriorPower.ιMulti B p (g ∘ v) := by
  apply Subtype.ext
  change semiExterior g (ιMulti A p v) = ιMulti B p (g ∘ v)
  induction p with
  | zero => rw [ιMulti_zero_apply,ιMulti_zero_apply,map_one]
  | succ p ih =>
    rw [ιMulti_succ_apply,ιMulti_succ_apply,map_mul,semi_ι,ih]
    rfl

end
end Commuting.Excess
