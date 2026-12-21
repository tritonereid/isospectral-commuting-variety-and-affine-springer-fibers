import Commuting.Hartogs
import Commuting.Comparison
import Commuting.Weyl

namespace Commuting.Ginzburg
open CategoryTheory HomologicalComplex
noncomputable section
universe u

/-- Algebraic inputs on the reduced support of Gi 4.4.6 and 4.5.1.
The last condition expresses the restriction at the generic point. -/
structure RankOne (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  good : NormalInCodimOne R
  depth : Depth.MaximalCM R S
  generic : Birational (algebraMap R S)

namespace RankOne
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S] (H : RankOne R S)

/-- This is constructed, not supplied as part of the input. -/
def compare : S ≃ₐ[R] Normalize.Ring R :=
  Classical.choice (exists_normalization H.depth H.generic H.good)

include H in
/-- Gi 1.3.4, CM part, via the maximal CM module in the
Harish-Chandra comparison. -/
theorem cm : CohenMacaulay (Normalize.Ring R) :=
  CohenMacaulay.of_equiv H.compare.symm.toRingEquiv (Depth.finite_algebra H.depth)

/-- Compatibility with any symmetry of the support, including one
that acts nontrivially on R. -/
theorem equivariant (g : R ≃+* R) (h : S ≃+* S)
    (comm : ∀ a, h (algebraMap R S a) = algebraMap R S (g a)) (x : S) :
    H.compare (h x) = Normalize.lift g (H.compare x) := by
  obtain ⟨a,c,ha,he⟩ := H.generic x
  have na : algebraMap R (Normalize.Ring R) (g a) ≠ 0 := by
    intro hn
    have e : algebraMap R (FractionRing R) (g a) = 0 := congrArg Subtype.val hn
    rw [← map_zero (algebraMap R _)] at e
    exact (map_ne_zero_of_mem_nonZeroDivisors g g.injective
      (mem_nonZeroDivisors_iff_ne_zero.mpr ha)) (IsFractionRing.injective R _ e)
  have he' : algebraMap R S (g a) * h x = algebraMap R S (g c) := by
    rw [← comm,← map_mul,he,comm]
  have e : algebraMap R (Normalize.Ring R) a * H.compare x =
      algebraMap R (Normalize.Ring R) c := by rw [← H.compare.commutes,← map_mul,he,H.compare.commutes]
  have lift (z : R) : Normalize.lift g (algebraMap R (Normalize.Ring R) z) =
      algebraMap R (Normalize.Ring R) (g z) := Subtype.ext (Normalize.on_base g z)
  apply mul_left_cancel₀ na
  have left : algebraMap R (Normalize.Ring R) (g a) * H.compare (h x) =
      algebraMap R (Normalize.Ring R) (g c) := by
    rw [← H.compare.commutes,← map_mul,he',H.compare.commutes]
  rw [left,← lift,← lift,← map_mul,e]

/-- Preservation and reflection of all characters, in particular
the bidegrees of the two dilation actions. -/
theorem weights {T : Type*} (g : T → R ≃+* R) (h : T → S ≃+* S)
    (comm : ∀ u a, h u (algebraMap R S a) = algebraMap R S (g u a))
    (χ : T → R) (x : S) :
    (∀ u, Normalize.lift (g u) (H.compare x) = algebraMap R _ (χ u) * H.compare x) ↔
    (∀ u, h u x = algebraMap R S (χ u) * x) := by
  apply forall_congr'
  intro u
  rw [← H.equivariant (g u) (h u) (comm u),← H.compare.commutes,← map_mul,
    H.compare.injective.eq_iff]
end RankOne

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
    [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S]
    (N : CochainComplex (ModuleCat.{u} A) ℤ)

/-- Affine cohomology identification with the associated graded module.
The concentration and module identification are the two geometric
assertions taken from Gi 4.4.6. -/
structure Concentrated (S : Type u) [CommRing S] [Algebra A S] where
  vanish : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (N.homology i)
  identify : N.homology 0 ≅ ModuleCat.of A S

variable {N} (Z : Concentrated N S) (H : RankOne R S)

def affineZero : N.homology 0 ≅ ModuleCat.of A (Normalize.Ring R) :=
  Z.identify ≪≫ (H.compare.restrictScalars A).toLinearEquiv.toModuleIso

include Z H in
/-- Gi 4.5.3 on an affine model, now also deriving the comparison
with the normalization, together with the CM part of Gi 1.3.4. -/
theorem affine453 :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (N.homology i)) ∧
    Nonempty (N.homology 0 ≅ ModuleCat.of A (Normalize.Ring R)) ∧
    Nonempty (S ≃ₐ[R] Normalize.Ring R) ∧ CohenMacaulay (Normalize.Ring R) :=
  ⟨Z.vanish,⟨affineZero Z H⟩,⟨H.compare⟩,H.cm⟩

/-- The comparison for the Borel Koszul complex after filtration. -/
def borelZero (F : FlagFiltration N) :
    (F.J 0).homology 0 ≅ ModuleCat.of A (Normalize.Ring R) := by
  letI := F.iso_proj Z.vanish
  exact asIso (homologyMap (F.proj 0) 0) ≪≫
    (homologyFunctor _ (ComplexShape.up ℤ) 0).mapIso F.bottom ≪≫ affineZero Z H

end
end Commuting.Ginzburg
