import Commuting.FlagLayer

namespace Commuting.Exterior
open ExteriorAlgebra DirectSum
open scoped TensorProduct
noncomputable section
universe u
variable {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
  (a : T →ₗ[R] M) (d : Module.Dual R M) (h : ∀ v, d (a v) = 0)

def filteredD (j : ℕ) : J a j →ₗ[R] J a j :=
  ((contraction d).comp (J a j).subtype).codRestrict _
    (fun x => J_stable a d h j x.property)

def layerD (j : ℕ) : Layer a j →ₗ[R] Layer a j :=
  Submodule.mapQ _ _ (filteredD a d h j) (by
    intro x hx
    change contraction d x.val ∈ J a (j+1)
    exact J_stable a d h (j+1) hx)

theorem layerD_sq (j : ℕ) (x : Layer a j) :
    layerD a d h j (layerD a d h j x) = 0 := by
  obtain ⟨t,rfl⟩ := (higher a j).mkQ_surjective x
  change (higher a j).mkQ (filteredD a d h j (filteredD a d h j t)) = 0
  rw [show filteredD a d h j (filteredD a d h j t) = 0 from
    Subtype.ext (square d t.val), map_zero]

namespace Splitting
variable (D : Splitting R T N M) (hd : ∀ v, d (D.a v) = 0)

include hd in
theorem cycles {j : ℕ} (v : ⋀[R]^j T) :
    contraction d (ExteriorAlgebra.map D.a v.val) = 0 := by
  rw [natural (0 : Module.Dual R T) D.a d hd v.property]
  simp [contraction]

theorem natural_section (x : ExteriorAlgebra R N) :
    contraction d (ExteriorAlgebra.map D.s x) =
      ExteriorAlgebra.map D.s (contraction (d.comp D.s) x) := by
  induction x using Decomposition.inductionOn (fun n => ⋀[R]^n N) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | homogeneous x => exact natural (d.comp D.s) D.s d (fun _ => rfl) x.property

include hd in
theorem insert_differential (j : ℕ) (x : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N) :
    contraction d (D.insert j x) =
    D.insert j ((-1 : R)^j • TensorProduct.map LinearMap.id (contraction (d.comp D.s)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,smul_add,map_add,hx,hy]
  | tmul v y =>
    rw [D.insert_pure,leibniz d (map_degree D.a v.property),D.cycles d hd,
      zero_mul,zero_add,D.natural_section,TensorProduct.map_tmul,LinearMap.id_apply,
      map_smul,D.insert_pure]

/-- The isomorphism of the j-th layer with the shifted Koszul complex
intertwines the differentials with precisely the shift sign. -/
theorem layer_differential (j : ℕ) (x : (⋀[R]^j T) ⊗[R] ExteriorAlgebra R N) :
    layerD D.a d hd j (D.layerIso j x) =
      D.layerIso j ((-1 : R)^j • TensorProduct.map LinearMap.id (contraction (d.comp D.s)) x) := by
  exact congrArg (higher D.a j).mkQ (Subtype.ext (D.insert_differential d hd j x))

theorem insert_degree (j n : ℕ) (v : ⋀[R]^j T) (y : ⋀[R]^n N) :
    D.insert j (v ⊗ₜ[R] y.val) ∈ ⋀[R]^(j+n) M := by
  rw [D.insert_pure]
  exact SetLike.GradedMul.mul_mem (map_degree D.a v.property) (map_degree D.s y.property)

end Splitting
end
end Commuting.Exterior
