import Commuting.Volume

namespace Commuting.Exterior.Volume
open ExteriorAlgebra DirectSum
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {n i j : ℕ} (V : Volume R M n)

/-- Exterior multiplication followed by projection onto the top coefficient. -/
def pairing (i j : ℕ) : (⋀[R]^i M) →ₗ[R] Module.Dual R (⋀[R]^j M) where
  toFun x := V.out.comp ((LinearMap.mul R _ x.val).comp (⋀[R]^j M).subtype)
  map_add' := by
    intro x y
    ext z
    change V.out ((x.val+y.val)*z.val) = V.out (x.val*z.val) + V.out (y.val*z.val)
    rw [add_mul,map_add]
  map_smul' := by
    intro r x
    ext z
    change V.out ((r • x.val)*z.val) = r • V.out (x.val*z.val)
    rw [smul_mul_assoc,map_smul]

theorem detects_piece (h : i+j=n) (x : ⋀[R]^i M)
    (hx : V.pairing i j x = 0) : x = 0 := by
  apply Subtype.ext
  apply V.detects
  intro y
  induction y using Decomposition.inductionOn (fun m => ⋀[R]^m M) with
  | zero => rw [mul_zero,map_zero]
  | add a b ha hb => rw [mul_add,map_add,ha,hb,zero_add]
  | @homogeneous l y =>
    by_cases hl : l = j
    · subst l
      exact DFunLike.congr_fun hx y
    · exact V.vanishes (i := i+l) (by omega) (SetLike.GradedMul.mul_mem x.property y.property)

theorem project_left (h : i+j=n) (x : ExteriorAlgebra R M) (y : ⋀[R]^j M) :
    V.out ((Splitting.piece R M i x).val * y.val) = V.out (x * y.val) := by
  induction x using Decomposition.inductionOn (fun m => ⋀[R]^m M) with
  | zero => rw [map_zero,Submodule.coe_zero]
  | add a b ha hb =>
    rw [map_add,Submodule.coe_add,add_mul,add_mul,map_add,map_add,ha,hb]
  | @homogeneous l x =>
    by_cases hl : l = i
    · subst l
      rw [Splitting.piece_eq]
    · rw [Splitting.piece_zero hl x.property,Submodule.coe_zero,zero_mul,map_zero]
      exact (V.vanishes (i := l+j) (by omega) (SetLike.GradedMul.mul_mem x.property y.property)).symm

/-- Complementary exterior powers are in perfect duality over any
commutative ring, after choosing a volume. -/
def perfect (h : i+j=n) : (⋀[R]^i M) ≃ₗ[R] Module.Dual R (⋀[R]^j M) :=
  LinearEquiv.ofBijective (V.pairing i j) (by
    constructor
    · exact (injective_iff_map_eq_zero _).mpr (V.detects_piece h)
    · intro f
      obtain ⟨x,hx⟩ := V.represents (f.comp (Splitting.piece R M j))
      refine ⟨Splitting.piece R M i x,LinearMap.ext fun y => ?_⟩
      change V.out (_ * y.val) = f y
      rw [V.project_left h x y,hx,LinearMap.comp_apply,Splitting.piece_eq])

theorem perfect_apply (h : i+j=n) (x : ⋀[R]^i M) (y : ⋀[R]^j M) :
    V.perfect h x y = V.out (x.val*y.val) := rfl

def topLine : (⋀[R]^n M) ≃ₗ[R] R := by
  let f := V.out.comp (⋀[R]^n M).subtype
  refine LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x hx
    apply V.detects_piece (j := 0) (Nat.add_zero _)
    ext y
    obtain ⟨y,hy⟩ := y
    rw [exteriorPower,pow_zero] at hy
    obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hy
    change V.out (x.val * algebraMap R _ r) = 0
    change V.out x.val = 0 at hx
    rw [← Algebra.commutes,← Algebra.smul_def,map_smul,hx,smul_zero]
  · intro r
    let g : Module.Dual R (ExteriorAlgebra R M) := r • algebraMapInv.toLinearMap
    obtain ⟨x,hx⟩ := V.represents g
    let one : ⋀[R]^0 M := ⟨1,SetLike.GradedOne.one_mem (A := fun n => ⋀[R]^n M)⟩
    refine ⟨Splitting.piece R M n x,?_⟩
    have he := V.project_left (Nat.add_zero n) x one
    change V.out (_ * 1) = V.out (x*1) at he
    rw [mul_one,hx] at he
    change V.out (Splitting.piece R M n x).val = r
    rw [he]
    simp [g]

/-- The top-valued version is canonical before trivialising the determinant. -/
def perfectDet (h : i+j=n) :
    (⋀[R]^i M) ≃ₗ[R] ((⋀[R]^j M) →ₗ[R] (⋀[R]^n M)) :=
  (V.perfect h).trans (LinearEquiv.arrowCongr (LinearEquiv.refl R _) V.topLine.symm)

theorem perfectDet_apply (h : i+j=n) (x : ⋀[R]^i M) (y : ⋀[R]^j M) :
    (V.perfectDet h x y).val = x.val*y.val := by
  have hm : x.val*y.val ∈ ⋀[R]^n M := h ▸
    (show x.val*y.val ∈ ⋀[R]^(i+j) M from SetLike.GradedMul.mul_mem x.property y.property)
  apply congrArg Subtype.val (show V.perfectDet h x y = ⟨_,hm⟩ from ?_)
  exact V.topLine.symm_apply_eq.mpr rfl

end
end Commuting.Exterior.Volume
