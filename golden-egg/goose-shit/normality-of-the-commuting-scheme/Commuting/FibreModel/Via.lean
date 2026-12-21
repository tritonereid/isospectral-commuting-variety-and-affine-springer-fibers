import Commuting.FibreModel.Action
import Commuting.FibreModel.Restriction

/-! Passing between a marked complex and its unmarked pushforward.
The regularity hypothesis is on unmarked H⁰. The same module carries
the product and the new algebra action. -/
namespace Commuting.FibreModel
open CategoryTheory
noncomputable section
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] (θ : A →+* R)
    (φ : R →+* S) (N : Koszul.Complex R)

abbrev via : Koszul.Complex A :=
  ((ModuleCat.restrictScalars θ).mapHomologicalComplex (ComplexShape.up ℤ)).obj N

def viaHomology (n : ℤ) :
    (via θ N).homology n ≅ (ModuleCat.restrictScalars θ).obj (N.homology n) :=
  (N.sc n).mapHomologyIso (ModuleCat.restrictScalars θ)

theorem regular_marked {d : A} (h : IsSMulRegular ((via θ N).homology 0) d) :
    IsSMulRegular (N.homology 0) (θ d) :=
  ((viaHomology θ N 0).toLinearEquiv.isSMulRegular_congr d).mp h

def chartModule (L : Type u) [CommRing L] [Algebra S L] : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars ((algebraMap S L).comp φ)).obj (ModuleCat.of L L)

variable {N} {K : Koszul.Complex R} {d : A}
    {L : Type u} [CommRing L] [Nontrivial L] [Algebra S L] [IsLocalization.Away (φ (θ d)) L]

theorem descent (hφ : Function.Surjective φ) (hd : IsSMulRegular ((via θ N).homology 0) d)
    (h : Restricts (θ d) N K) (e : K.homology 0 ≅ chartModule φ L) :
    Nonempty (DescentData φ (N.homology 0) (θ d)) := by
  obtain ⟨f,hf⟩ := h.on_homology 0
  letI : Algebra R L := ((algebraMap S L).comp φ).toAlgebra
  let g : N.homology 0 →ₗ[R] L := e.toLinearEquiv.toLinearMap.comp f
  haveI : IsLocalizedModule (Submonoid.powers (θ d)) g :=
    IsLocalizedModule.of_linearEquiv _ f e.toLinearEquiv
  exact DescentData.of_localization φ (θ d) hφ (regular_marked θ N hd) g
    (fun _ _ => rfl)

variable {φ}

def DescentData.identification (D : DescentData φ (N.homology 0) (θ d))
    (p : Product R (N.homology 0)) :
    letI := D.ring p
    letI := D.ambient p θ
    (via θ N).homology 0 ≅ ModuleCat.of A (N.homology 0) :=
  letI := D.ring p
  letI := D.ambient p θ
  viaHomology θ N 0 ≪≫ D.forgetIso p θ

end
end Commuting.FibreModel
