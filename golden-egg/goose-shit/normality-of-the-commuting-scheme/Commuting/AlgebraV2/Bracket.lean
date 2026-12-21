import Commuting.AlgebraV2.Tower
import Commuting.Homology

/-! The cochain version of Kg. Its distinguished class is represented
by the empty exterior word, so a map on H⁰ is determined by its value
on this particular class. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Exterior ExteriorAlgebra Vanishing
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L)

def kgUnit : Z (Kg e) 0 :=
  ⟨wedgeIn e 0 (wedge e []),@Subsingleton.elim _ (kg_zero e 1 (by decide)) _ _⟩

def kgWord : Ambient ι k →ₗ[Ambient ι k] Wedge ι k 0 :=
  LinearMap.toSpanSingleton _ _ (wedge e [])

omit [Fintype ι] in
theorem kgWord_val (a : Ambient ι k) :
    (kgWord e a).val = algebraMap (Ambient ι k) (ExteriorAlgebra (Ambient ι k) (E ι k)) a := by
  change a • (1 : ExteriorAlgebra (Ambient ι k) (E ι k)) = _
  rw [Algebra.smul_def,mul_one]

omit [Fintype ι] in
theorem kgWord_surj : Function.Surjective (kgWord e) := by
  rintro ⟨x,hx⟩
  rw [exteriorPower,pow_zero,Submodule.mem_one] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,Subtype.ext (kgWord_val e a)⟩

def kgClass : Ambient ι k →ₗ[Ambient ι k] (Kg e).homology 0 :=
  LinearMap.toSpanSingleton _ _ (project (Kg e) 0 (kgUnit e))

theorem kgClass_surj : Function.Surjective (kgClass e) := by
  intro z
  obtain ⟨x,rfl⟩ := project_surj _ _ z
  obtain ⟨v,hv⟩ := (wedgeIso e 0).symm.toLinearEquiv.surjective x.val
  obtain ⟨a,rfl⟩ := kgWord_surj e v
  refine ⟨a,?_⟩
  rw [kgClass,LinearMap.toSpanSingleton_apply,← map_smul]
  apply congrArg (project (Kg e) 0)
  apply Subtype.ext
  change a • wedgeIn e 0 (wedge e []) = x.val
  rw [← map_smul]
  exact hv

theorem kgClass_kernel : LinearMap.ker (kgClass e) = bracketIdeal e := by
  ext a
  rw [LinearMap.mem_ker,kgClass,LinearMap.toSpanSingleton_apply,← map_smul,project_eq_zero]
  have equiv : kgWord e a ∈ LinearMap.range (differential (dMinusOne e) 0) ↔
      a ∈ bracketIdeal e := by
    rw [range_delta,LinearMap.mem_ker]
    change (LinearMap.range (dMinusOne e)).mkQ (algebraMapInv (kgWord e a).val) = 0 ↔ _
    rw [kgWord_val,algebraMap_leftInverse,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      Commuting.boundaries]
  rw [← equiv]
  have h (v : Wedge ι k 1) :
      (Kg e).d (-1) 0 (wedgeIn e 1 v) = (a • kgUnit e).val ↔
        differential (dMinusOne e) 0 v = kgWord e a := by
    change δ (Kg e) 0 (wedgeIn e 1 v) = a • wedgeIn e 0 (wedge e []) ↔ _
    rw [wedge_comm,← map_smul]
    exact (wedgeIso e 0).symm.toLinearEquiv.injective.eq_iff
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨v,he⟩ := (wedgeIso e 1).symm.toLinearEquiv.surjective y
    exact ⟨v,(h v).mp ((congrArg ((Kg e).d (-1) 0) he).trans hy)⟩
  rintro ⟨v,hv⟩
  exact ⟨wedgeIn e 1 v,(h v).mpr hv⟩

def kgCohomology : Coord e ≃ₗ[Ambient ι k] (Kg e).homology 0 :=
  (Submodule.quotEquivOfEq _ _ (kgClass_kernel e).symm).trans
    ((kgClass e).quotKerEquivOfSurjective (kgClass_surj e))

theorem kgCohomology_mk (a : Ambient ι k) :
    kgCohomology e (Ideal.Quotient.mk (bracketIdeal e) a) =
      a • project (Kg e) 0 (kgUnit e) := rfl

end
end Commuting.GlobalDual
