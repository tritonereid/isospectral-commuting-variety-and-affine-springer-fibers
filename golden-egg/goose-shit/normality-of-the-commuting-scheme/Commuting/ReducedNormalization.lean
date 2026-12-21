import Commuting.Reduced

namespace Commuting.Pencil
noncomputable section
variable {k V A A' R W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [CommRing A] [CommRing A'] [CommRing R] [Algebra k R] [Group W] [Fintype W]
    {σ : W →* (R ≃+* R)} {f : A →+* R}

/-- The pencil descends along any quotient through which the projection factors. -/
def quotient (H : Pencil f σ k V) (q : A →+* A') (hq : Function.Surjective q)
    (g : A' →+* R) (he : ∀ a, g (q a) = f a) : Pencil g σ k V where
  left := H.left
  right := H.right
  scalars r := by
    obtain ⟨a,ha⟩ := H.scalars r
    exact ⟨q a,(he a).trans ha⟩
  fixed w a := by
    obtain ⟨x,rfl⟩ := hq a
    rw [he,H.fixed]
  generates U ha := H.generates U (fun a => he a ▸ ha (q a))
  descends v c d := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨a,ha⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp (H.descends v c d) n
    exact ⟨q a,(he a).trans ha⟩
end
end Commuting.Pencil

namespace Commuting.OrbitData
noncomputable section
variable {k L ι G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L) (P : OrbitData k L G)
    {W : Type*} [Group W] [Fintype W] (S : Reparam P W)
    (restriction : P.Chevalley e S)

local instance reducedAction : Algebra (ReducedCoord e) (P.imageRing e) :=
  (P.reducedProjection e).toAlgebra

def reducedPencil :
    Pencil (algebraMap (ReducedCoord e) (P.imageRing e)) (S.action e) k (P.t →ₗ[k] k) :=
  (P.pencil e S restriction).quotient (Ideal.Quotient.mk (nilradical (Coord e)))
    Ideal.Quotient.mk_surjective
    (P.reducedProjection e) (fun _ => rfl)

variable [IsDomain (P.imageRing e)] (density : P.DensePairs e)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- Gi 1.5.1(i), the first isomorphism on the entire reduced commuting
variety. Neither the scheme's reducedness nor normality is used. -/
def reduced151 :
    letI := P.reduced_domain e density
    integralClosure (ReducedCoord e) (FractionRing (ReducedCoord e)) ≃ₐ[ReducedCoord e]
      (P.reducedPencil e S restriction).fixedRing := by
  letI := P.reduced_domain e density
  exact (P.reducedPencil e S restriction).normalizationIso (P.reduced_injective e density)

include restriction density in
set_option maxHeartbeats 1200000 in
/-- Gi 1.3.5, now stated on the normalization of the nilradical quotient. -/
theorem reduced135 (cmX : CohenMacaulay (P.normalized e)) :
    letI := P.reduced_domain e density
    CohenMacaulay (integralClosure (ReducedCoord e) (FractionRing (ReducedCoord e))) := by
  letI := P.reduced_domain e density
  exact (P.reducedPencil e S restriction).normalizationCM (P.reduced_injective e density) cmX

end
end Commuting.OrbitData
