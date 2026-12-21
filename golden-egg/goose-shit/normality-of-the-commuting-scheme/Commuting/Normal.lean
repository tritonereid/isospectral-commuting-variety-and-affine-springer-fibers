import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Commuting
variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]

/-- Relative saturation inside a domain. -/
def Saturated (f : A →+* B) : Prop :=
  ∀ (a c : A) (b : B), a ≠ 0 → f a * b = f c → ∃ x, f x = b

/-- Normality descends to a saturated subring. -/
theorem normal_of_saturated [IsIntegrallyClosed B] (f : A →+* B)
    (inj : Function.Injective f) (sat : Saturated f) : IsIntegrallyClosed A := by
  letI : IsDomain A := inj.isDomain f
  let g := (algebraMap B (FractionRing B)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B _).comp inj
  let j : FractionRing A →+* FractionRing B := IsFractionRing.lift hg
  have comm (x : A) : j (algebraMap A (FractionRing A) x) = g x :=
    IsFractionRing.lift_algebraMap hg x
  refine (isIntegrallyClosed_iff (FractionRing A)).mpr ?_
  intro z hz
  have hi : IsIntegral B (j z) :=
    IsIntegral.map_of_comp_eq f j (RingHom.ext fun x => (comm x).symm) hz
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨c, a, ha, he⟩ := IsFractionRing.div_surjective (A := A) z
  have ha' := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have hn : algebraMap A (FractionRing A) a ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A _) ha
  have rel := congrArg j ((div_eq_iff hn).mp he).symm
  rw [map_mul, comm, comm, ← hb] at rel
  have eq : f a * b = f c := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, mul_comm]
    exact rel
  obtain ⟨x, hx⟩ := sat a c b ha' eq
  refine ⟨x, j.injective ?_⟩
  rw [comm, ← hb]
  exact congrArg (algebraMap B (FractionRing B)) hx

variable [Algebra A B]

theorem cancel_retract (p : B →ₗ[A] A) (hp : Function.LeftInverse p (algebraMap A B))
    (a c : A) (b : B) (ha : a ≠ 0) (he : algebraMap A B a * b = algebraMap A B c) :
    algebraMap A B (p b) = b := by
  have h : a * p b = c := by
    rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, he, hp c]
  apply mul_left_cancel₀ (show algebraMap A B a ≠ 0 by
    rw [← map_zero (algebraMap A B)]
    exact hp.injective.ne ha)
  rw [← map_mul, h, he]

/-- A module retraction into a normal domain proves normality without
requiring the fraction field of the larger domain to be the smaller one. -/
theorem normal_of_retract [IsIntegrallyClosed B] (p : B →ₗ[A] A)
    (hp : Function.LeftInverse p (algebraMap A B)) : IsDomain A ∧ IsIntegrallyClosed A :=
  ⟨hp.injective.isDomain (algebraMap A B),
    normal_of_saturated _ hp.injective fun a c b ha he =>
      ⟨p b, cancel_retract p hp a c b ha he⟩⟩

variable {W : Type*} (σ : W → B ≃ₐ[A] B)

def invariants : Subalgebra A B where
  carrier := {b | ∀ w, σ w b = b}
  zero_mem' w := map_zero _
  one_mem' w := map_one _
  add_mem' := by intro x y hx hy w; rw [map_add, hx w, hy w]
  mul_mem' := by intro x y hx hy w; rw [map_mul, hx w, hy w]
  algebraMap_mem' := by intro a w; exact (σ w).commutes a

/-- Gi 1.5.1(i), normality part of the quotient argument in §6.4. -/
theorem normal_invariants [IsIntegrallyClosed B] :
    IsIntegrallyClosed (invariants σ) := by
  apply normal_of_saturated (invariants σ).val.toRingHom Subtype.val_injective
  intro a c b ha he
  change (a : B) * b = (c : B) at he
  refine ⟨⟨b, ?_⟩, rfl⟩
  intro w
  apply mul_left_cancel₀ (show (a : B) ≠ 0 from fun h => ha (Subtype.ext h))
  conv_lhs => lhs; rw [← a.property w]
  rw [← map_mul, he, c.property w]

/-- Generic equality of function fields, expressed by clearing denominators. -/
def Birational (f : A →+* B) : Prop :=
  ∀ b : B, ∃ a c : A, a ≠ 0 ∧ f a * b = f c

noncomputable def fixedEquiv (p : B →ₗ[A] A)
    (hp : Function.LeftInverse p (algebraMap A B))
    (hb : Birational (algebraMap A (invariants σ))) :
    A ≃ₐ[A] invariants σ :=
  AlgEquiv.ofBijective (Algebra.ofId A (invariants σ)) (by
    constructor
    · intro x y h
      exact hp.injective (congrArg (fun z : invariants σ => (z : B)) h)
    · intro b
      obtain ⟨a,c,ha,he⟩ := hb b
      exact ⟨p b, Subtype.ext (cancel_retract p hp a c b ha
        (congrArg (fun z : invariants σ => (z : B)) he))⟩)

end Commuting
