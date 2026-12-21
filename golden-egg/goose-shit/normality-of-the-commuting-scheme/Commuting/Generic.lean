import Commuting.GoingDown
import Commuting.Normalization
import Commuting.Main

namespace Commuting
noncomputable section
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {W : Type*}
    [Group W] (σ : W →* (B ≃ₐ[A] B))

/-- Generic Galois input. When A is not yet known to be reduced,
this is invoked only under an explicit domain hypothesis. -/
structure GenericCover where
  F : Type u
  E : Type u
  [fieldF : Field F]
  [fieldE : Field E]
  [af : Algebra A F]
  [frac : IsFractionRing A F]
  [ae : Algebra A E]
  [fe : Algebra F E]
  [tower : IsScalarTower A F E]
  [finite : FiniteDimensional F E]
  [galois : IsGalois F E]
  j : B →ₐ[A] E
  inj : Function.Injective j
  covers : ∀ g : E ≃ₐ[F] E, ∃ w, ∀ b, g (j b) = j (σ w b)

namespace GenericCover
attribute [local instance] fieldF fieldE af frac ae fe tower finite galois

theorem denominators [IsDomain A] (H : GenericCover σ) :
    Birational (algebraMap A (invariants σ)) := by
  intro b
  obtain ⟨x,hx⟩ := Ginzburg.generic_fixed σ H.j H.covers b
  obtain ⟨c,a,ha,he⟩ := IsFractionRing.div_surjective (A := A) x
  have hn : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  refine ⟨a,c,hn,Subtype.ext (H.inj ?_)⟩
  change H.j (algebraMap A B a * (b : B)) = H.j (algebraMap A B c)
  have he' := (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective A H.F)).mpr hn)).mp he
  rw [map_mul,H.j.commutes,H.j.commutes,IsScalarTower.algebraMap_apply A H.F H.E,
    IsScalarTower.algebraMap_apply A H.F H.E,← hx,he',map_mul,mul_comm]

end GenericCover

variable {k L ι : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) {U : Type u} [CommRing U] [Algebra (Coord e) U]
    [IsDomain U] [IsIntegrallyClosed U] [Fintype W] [DecidableEq W]
    (action : W →* (U ≃ₐ[Coord e] U))
    (E : ℕ → AddSubgroup U) [GradedRing E]
    (D : ℕ × ℕ → AddSubgroup U) [GradedRing D]

/-- The generic cover needs only be supplied after
the retraction has proved that the original, unradicalized ring is a domain. -/
theorem from_generic
    (t : U →ₗ[Coord e] Coord e) (H : TraceCharts e W t)
    (graded : ∀ i x, x ∈ totalPiece e i → algebraMap (Coord e) U x ∈ E i)
    (bigraded : ∀ i x, x ∈ biPiece e i → algebraMap (Coord e) U x ∈ D i)
    (cover : IsDomain (Coord e) → Nonempty (GenericCover action))
    (cmX : CohenMacaulay U) :
    Nonempty (GradedFixedIso (biPiece e) D action) ∧ IsDomain (Coord e) ∧
      IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) := by
  obtain ⟨p,hp⟩ := proposition e E graded t H
  obtain ⟨hd,hn⟩ := normal_of_retract p hp
  obtain ⟨G⟩ := cover hd
  let f := fixedEquiv action p hp (GenericCover.denominators action G)
  have hu : IsUnit (Fintype.card W : invariants action) := by
    have hk : IsUnit (Fintype.card W : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa using (hk.map (algebraMap k (Coord e))).map f.toRingEquiv
  exact ⟨⟨⟨f,fun _ => rfl,reflect_degree _ D _ hp.injective bigraded⟩⟩,hd,hn,
    CohenMacaulay.of_equiv f.toRingEquiv (Ginzburg.fixed_cm action hu cmX)⟩
end
end Commuting
