import Commuting.Roots.Orthogonal

/-! The projection of b to its Cartan quotient. -/
namespace Commuting.Flag.Chamber
open LieAlgebra LieModule Module
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    [FiniteDimensional k L]

def ofT : H →ₗ[k] C.b where
  toFun x := ⟨x,C.cartan_le x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ofN : C.pos →ₗ[k] C.b where
  toFun x := ⟨x,C.pos_le x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional k L] in
theorem range_ofN (x : C.b) : x ∈ LinearMap.range C.ofN ↔ (x : L) ∈ C.pos := by
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

theorem bracket_range (D : Diagonal H) (x y : C.b) : ⁅x,y⁆ ∈ LinearMap.range C.ofN :=
  (C.range_ofN _).mpr (C.commutator D x.property y.property)

variable [IsTriangularizable k H L] {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)
include B

theorem addition : Function.Bijective (C.ofT.coprod C.ofN) := by
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    have he : (x : L) + y = 0 := congrArg Subtype.val h
    have hy : (x : L) ∈ C.pos := (eq_neg_of_add_eq_zero_left he).symm ▸ C.pos.neg_mem y.property
    have hx := Submodule.disjoint_def.mp (C.disjoint B) _ x.property hy
    rw [hx,zero_add] at he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext he)
  · intro x
    have hx : x.val ∈ H.toSubmodule ⊔ C.pos := by rw [← C.b_eq]; exact x.property
    obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext h⟩

def split : (H × C.pos) ≃ₗ[k] C.b :=
  LinearEquiv.ofBijective (C.ofT.coprod C.ofN) (C.addition B)

theorem split_apply (t : H) (x : C.pos) : C.split B (t,x) = C.ofT t + C.ofN x := rfl

theorem split_left (t : H) : (C.split B).symm (C.ofT t) = (t,0) := by
  rw [LinearEquiv.symm_apply_eq,split_apply,map_zero,add_zero]

theorem split_right (n : C.pos) : (C.split B).symm (C.ofN n) = (0,n) := by
  rw [LinearEquiv.symm_apply_eq,split_apply,map_zero,zero_add]

def project : C.b →ₗ[k] H :=
  (LinearMap.fst k H C.pos).comp (C.split B).symm.toLinearMap

theorem project_left (x : H) : C.project B (C.ofT x) = x := by
  change ((C.split B).symm _).1 = _
  rw [split_left]

theorem project_right (x : C.pos) : C.project B (C.ofN x) = 0 := by
  change ((C.split B).symm _).1 = _
  rw [split_right]

theorem project_surjective : Function.Surjective (C.project B) :=
  fun x => ⟨C.ofT x,C.project_left B x⟩

theorem ker : LinearMap.ker (C.project B) = LinearMap.range C.ofN := by
  ext v
  obtain ⟨⟨t,n⟩,rfl⟩ := (C.split B).surjective v
  rw [LinearMap.mem_ker,split_apply]
  constructor
  · rw [map_add,project_left,project_right,add_zero]
    intro ht
    exact ⟨n,by rw [ht,map_zero,zero_add]⟩
  · rintro ⟨n,hn⟩
    rw [← hn,project_right]

theorem project_bracket (D : Diagonal H) (x y : C.b) : C.project B ⁅x,y⁆ = 0 := by
  rw [← LinearMap.mem_ker,ker]
  exact C.bracket_range D x y

def abelianization : (C.b ⧸ LinearMap.range C.ofN) ≃ₗ[k] H :=
  (Submodule.quotEquivOfEq _ _ (C.ker B).symm).trans
    ((C.project B).quotKerEquivOfSurjective (C.project_surjective B))

theorem abelianization_mk (x : C.b) :
    C.abelianization B (Submodule.Quotient.mk x) = C.project B x := rfl

theorem dim_b : finrank k C.b = finrank k H + finrank k C.pos := by
  rw [← (C.split B).finrank_eq,Module.finrank_prod]

theorem dim_g : finrank k L = finrank k H + 2 * finrank k C.pos := by
  rw [← C.up.finrank_quotient_add_finrank,← C.dimensions B]
  change finrank k C.pos + finrank k C.b = _
  rw [C.dim_b B]
  omega

end
end Commuting.Flag.Chamber
