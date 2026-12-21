import Commuting.PolynomialCM
import Commuting.Normal

/-! The total fraction ring exists even before proving that the ring
is a domain. Thus the normalization in Gi 1.3.5 can be named first,
and identified with the original ring after establishing normality. -/
namespace Commuting.ShortV2
noncomputable section

abbrev reducedNormalization (R : Type*) [CommRing R] :=
  integralClosure (R ⧸ nilradical R) (FractionRing (R ⧸ nilradical R))

theorem cm_of_normal {R : Type*} [CommRing R] [IsReduced R] [IsIntegrallyClosed R]
    (h : CohenMacaulay (reducedNormalization R)) : CohenMacaulay R := by
  let S := R ⧸ nilradical R
  let q : R ≃+* S :=
    ((Ideal.quotEquivOfEq (nilradical_eq_bot_iff.mpr (inferInstance : IsReduced R))).trans
      (RingEquiv.quotientBot R)).symm
  letI : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv q
  let f : S ≃ₐ[S] reducedNormalization R := IsIntegralClosure.equiv S S (FractionRing S) _
  exact CohenMacaulay.of_equiv (q.trans f.toRingEquiv) h

end
end Commuting.ShortV2
