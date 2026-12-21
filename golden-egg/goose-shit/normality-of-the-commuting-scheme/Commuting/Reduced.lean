import Commuting.GiOrbit
import Mathlib.RingTheory.Nullstellensatz

/-! The reduction of the *whole* commuting scheme.  This file separates
the pointwise density statement from the passage to coordinate rings. -/
namespace Commuting
noncomputable section
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L)

/-- Coordinate ring of the reduced commuting variety. -/
abbrev ReducedCoord := Coord e ⧸ nilradical (Coord e)

open MvPolynomial in
theorem nilpotent_iff_vanish [IsAlgClosed k] (z : Coord e) :
    IsNilpotent z ↔ ∀ x y : L, ∀ h : ⁅x,y⁆ = 0, point e x y h z = 0 := by
  constructor
  · intro hz x y h
    exact (hz.map (point e x y h)).eq_zero
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  intro hp
  have hr : p ∈ (bracketIdeal e).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k),mem_vanishingIdeal_iff]
    intro a ha
    let x := e.equivFun.symm fun i => a (.inl i)
    let y := e.equivFun.symm fun i => a (.inr i)
    have eq : pairEval e x y = aeval a := by
      unfold pairEval
      congr 1
      funext i
      cases i with
      | inl i => exact congrFun (e.equivFun.apply_symm_apply (fun j => a (.inl j))) i
      | inr i => exact congrFun (e.equivFun.apply_symm_apply (fun j => a (.inr j))) i
    have h : ⁅x,y⁆ = 0 := (factors_iff e x y).mp (by
      rw [eq]
      exact fun q hq => ha q hq)
    rw [← eq]
    exact hp x y h
  obtain ⟨n,hn⟩ := hr
  exact ⟨n, by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

namespace OrbitData
variable (P : OrbitData k L G)

/-- Polynomial formulation of density of simultaneous Cartan pairs
among *points* of the commuting scheme. -/
def DensePairs : Prop :=
  ∀ z : Coord e, (∀ p : P.Param, point e _ _ (P.commute p) z = 0) →
    ∀ x y : L, ∀ h : ⁅x,y⁆ = 0, point e x y h z = 0

theorem dense_of_injective (inj : Function.Injective (P.pullback e)) : P.DensePairs e := by
  intro z hz x y h
  have he := inj (((P.ker_pullback e z).mpr hz).trans (map_zero _).symm)
  rw [he,map_zero]

theorem ker_projection [IsAlgClosed k] (density : P.DensePairs e) :
    RingHom.ker (P.projection e) = nilradical (Coord e) := by
  ext z
  rw [RingHom.mem_ker,mem_nilradical,nilpotent_iff_vanish]
  exact ⟨fun h => density z (fun p =>
    congrArg (fun r : P.imageRing e => (r : P.Param → k) p) h),
    fun h => Subtype.ext (funext fun p => h _ _ (P.commute p))⟩

def reducedEquiv [IsAlgClosed k] (density : P.DensePairs e) :
    ReducedCoord e ≃+* P.projected e :=
  (Ideal.quotEquivOfEq (P.ker_projection e density).symm).trans
    (P.projection e).quotientKerEquivRange

def reducedProjection : ReducedCoord e →+* P.imageRing e :=
  Ideal.Quotient.lift _ (P.projection e) (by
    letI := P.imageReduced e
    exact fun _ h => ((mem_nilradical.mp h).map (P.projection e)).eq_zero)

@[simp] theorem reducedProjection_mk (z : Coord e) :
    P.reducedProjection e (Ideal.Quotient.mk _ z) = P.projection e z := rfl

theorem reduced_injective [IsAlgClosed k] (density : P.DensePairs e) :
    Function.Injective (P.reducedProjection e) := by
  intro x y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  intro he
  apply (P.reducedEquiv e density).injective
  exact Subtype.ext he

theorem reduced_domain [IsAlgClosed k] [IsDomain (P.imageRing e)] (density : P.DensePairs e) :
    IsDomain (ReducedCoord e) :=
  Function.Injective.isDomain (P.reducedProjection e) (P.reduced_injective e density)
end OrbitData
end
end Commuting
