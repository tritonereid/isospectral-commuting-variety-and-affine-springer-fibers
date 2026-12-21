import Mathlib.RingTheory.Nullstellensatz

/-! Comparison on k-points suffices for comparison of generic
evaluations over algebraically closed extensions. All the algebras
used for specialization are finite type. -/
namespace Commuting.Descent
noncomputable section
variable {k R D K : Type*} [Field k] [CommRing R] [CommRing D] [Algebra k D]
    [Algebra.FiniteType k D] [Field K] [Algebra k K]

theorem closedPoint (k D : Type*) [Field k] [CommRing D] [Algebra k D]
    [Algebra.FiniteType k D] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (m : Ideal D) [m.IsMaximal] :
    ∃ f : D →ₐ[k] K, ∀ x, f x = 0 ↔ x ∈ m := by
  letI := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  let j : (D ⧸ m) →ₐ[k] K := IsAlgClosed.lift
  refine ⟨j.comp (Ideal.Quotient.mkₐ k m),?_⟩
  intro x
  rw [AlgHom.comp_apply,map_eq_zero_iff j j.injective]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem nullstellensatz [IsAlgClosed k] [IsReduced D] {x : D}
    (h : ∀ j : D →ₐ[k] k, j x = 0) : x = 0 := by
  haveI := isJacobsonRing_of_finiteType (A := k) (B := D)
  have hz : x ∈ (⊥ : Ideal D).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_,hm⟩
    obtain ⟨j,hj⟩ := closedPoint k D k m
    exact (hj x).mp (h j)
  exact (show IsNilpotent x from hz).eq_zero

theorem range_fg (j : D →ₐ[k] K) : j.range.FG :=
  j.range.fg_iff_finiteType.mpr
    (Algebra.FiniteType.of_surjective j.rangeRestrict j.rangeRestrict_surjective)

def ConstantOn (k : Type*) [Field k] [Algebra k D] (q : R →+* D) (d x : D) :=
  ∀ j j' : D →ₐ[k] k, (∀ a, j (q a) = j' (q a)) → j d ≠ 0 → j x = j' x

variable [IsAlgClosed k] {q : R →+* D} {d x : D}

theorem specialize (h : ConstantOn k q d x) (j j' : D →ₐ[k] K)
    (base : ∀ a, j (q a) = j' (q a)) (hd : j d ≠ 0) : j x = j' x := by
  let S := j.range ⊔ j'.range
  letI : Algebra.FiniteType k S :=
    S.fg_iff_finiteType.mp ((range_fg j).sup (range_fg j'))
  let u := j.codRestrict S fun y => (le_sup_left : j.range ≤ S) ⟨y,rfl⟩
  let v := j'.codRestrict S fun y => (le_sup_right : j'.range ≤ S) ⟨y,rfl⟩
  have he : u d * (u x - v x) = 0 := by
    apply nullstellensatz (k := k)
    intro f
    rw [map_mul,map_sub]
    by_cases hx : f (u d) = 0
    · rw [hx,zero_mul]
    have hx' : f (u x) = f (v x) :=
      h (f.comp u) (f.comp v) (fun a => congrArg f (Subtype.ext (base a))) hx
    rw [hx',sub_self,mul_zero]
  exact congrArg Subtype.val (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (fun h => hd (congrArg Subtype.val h))))

variable [Algebra k R] [Algebra R D] [IsScalarTower k R D]

omit [Algebra k K] in
theorem compare (h : ConstantOn k (algebraMap R D) d x) (j j' : D →+* K)
    (base : ∀ a, j (algebraMap R D a) = j' (algebraMap R D a)) (hd : j d ≠ 0) :
    j x = j' x := by
  letI := (j.comp (algebraMap k D)).toAlgebra
  let u : D →ₐ[k] K := { __ := j, commutes' := fun _ => rfl }
  let v : D →ₐ[k] K := {
    __ := j'
    commutes' := fun c => by
      change j' (algebraMap k D c) = j (algebraMap k D c)
      rw [IsScalarTower.algebraMap_apply k R D,base] }
  exact specialize h u v base hd

end
end Commuting.Descent
