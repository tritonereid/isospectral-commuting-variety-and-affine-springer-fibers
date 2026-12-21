import Commuting.Stabilizer.Cramer
import Commuting.Chevalley.Regular

/-! Compare two opposite Borels. On the open set where the moving
opposite nilradical is complementary to the chosen Borel, projection to
the Cartan quotient takes values in a single Weyl orbit. -/
namespace Commuting.Flag.Chamber
open Module LieAlgebra LieModule
noncomputable section
variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (C : Chamber H)
    [Group G] (A : Adjoint k L G) [FiniteDimensional k L]
    [IsTriangularizable k H L] {F : L ≃ₗ[k] Dual k L} (B : RootPairing H F)

omit [CharZero k] [FiniteDimensional k L] [IsTriangularizable k H L] in
theorem opposite_pos : C.opposite.pos = C.neg := by
  simp [pos,neg,part,opposite]

abbrev Space := C.opposite.pos × C.b

def system (g : G) : C.Space →ₗ[k] L where
  toFun z := A.act g z.1 + z.2
  map_add' z r := by
    change A.act g ((z.1:L) + r.1) + ((z.2:L) + r.2) = _ + _
    rw [equiv_add,add_add_add_comm]
  map_smul' a z := by
    change A.act g (a • (z.1:L)) + a • (z.2:L) = a • _
    rw [equiv_smul,smul_add]

include B in
omit [CharZero k] in
theorem size : finrank k C.Space = finrank k L := by
  unfold Space
  rw [finrank_prod,C.dim_b B]
  have h := C.dim_g B
  have h' := C.opposite.dim_g B
  omega

include B in
omit [CharZero k] in
theorem nonsingular (g : G) (hg : ∀ x ∈ C.opposite.pos, A.act g x ∈ C.opposite.pos) :
    Function.Bijective (C.system A g) := by
  have hs : Function.Surjective (C.system A g) := by
    intro y
    have hy : y ∈ C.b.toSubmodule ⊔ C.opposite.pos := by
      change y ∈ C.up ⊔ C.opposite.pos
      rw [opposite_pos,up_neg]; trivial
    obtain ⟨z,hz,x,hx,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨A.act g⁻¹ x,A.inverse_mem hg hx⟩,⟨z,hz⟩),?_⟩
    change A.act g (A.act g⁻¹ x) + z = z + x
    rw [A.inv',add_comm]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (C.size B)).mpr hs,hs⟩

omit [CharZero k] [FiniteDimensional k L] [IsTriangularizable k H L] in
theorem system_coeff (U : A.Affine) (z : C.Space) (l : Dual k L) :
    (fun g => l (C.system A g z)) ∈ U.O := by
  have he : (fun g => l (C.system A g z)) =
      (fun g => l (A.act g z.1)) + algebraMap k (G → k) (l z.2) := by
    funext g
    exact map_add l _ _
  rw [he]
  exact U.O.add_mem (U.regular _ _) (U.O.algebraMap_mem _)

variable (E : A.Integrates) (D : Diagonal H) (inv : Invariant F) (a : H) (ha : Regular H a)

include D E inv ha in
theorem orbit_value (g : G) (z : C.Space) (hz : C.system A g z = A.act g a) :
    ∃ w : A.W H, C.project B z.2 = A.action H w a := by
  let u := (a:L) - z.1
  have hu : u - a ∈ C.opposite.pos := by
    rw [show u - (a:L) = -(z.1:L) by unfold u; abel]
    exact C.opposite.pos.neg_mem z.1.property
  obtain ⟨r,_,hr⟩ := C.opposite.conjugate A (E.positive C.opposite) D a ha hu
  have he : A.act (g*r⁻¹) a = z.2 := by
    rw [A.mul,← hr,A.inv]
    change A.act g z.1 + z.2 = A.act g a at hz
    change (A.act g).toLinearEquiv ((a:L) - z.1) = _
    rw [map_sub]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hz.symm)
  obtain ⟨v,hv,hv'⟩ := C.moves_to_cartan A (E.positive C) D a ha inv (g*r⁻¹)
    (by rw [he]; exact z.2.property)
  let n : A.normalizer H := ⟨_,hv'⟩
  refine ⟨n,?_⟩
  let b := A.action H n a
  have hb : (b:L) - z.2 ∈ C.pos := by
    change A.act (v * (g * r⁻¹)) a - z.2 ∈ _
    rw [A.mul,he]
    exact hv _ z.2.property
  have h : C.ofT b - z.2 ∈ LinearMap.ker (C.project B) := by
    rw [ker,range_ofN]
    exact hb
  rw [LinearMap.mem_ker,map_sub,project_left,sub_eq_zero] at h
  exact h.symm
end
end Commuting.Flag.Chamber
