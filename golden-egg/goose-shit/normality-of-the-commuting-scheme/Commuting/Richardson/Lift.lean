import Commuting.Chevalley.Descent

/-! Lifting a dominant coordinate to the parameter space, and transferring a
test on closed points of two affine schemes to points over a larger field. -/
namespace Commuting.Descent
noncomputable section
variable {k K R D S : Type*} [Field k] [Field K] [Algebra k K] [CommRing R] [CommRing D]
    [CommRing S] [Algebra k R] [Algebra k D] [Algebra k S]
    [Algebra.FiniteType k D] [Algebra.FiniteType k S]

theorem lift_injective [IsDomain R] [IsDomain D] [Algebra R D] [IsScalarTower k R D]
    [IsAlgClosed K] (dominant : Function.Injective (algebraMap R D)) (i : R →ₐ[k] K)
    (inj : Function.Injective i) {d : D} (hd : IsIntegral R d) (hne : d ≠ 0) :
    ∃ j : D →ₐ[k] K, (∀ r, j (algebraMap R D r) = i r) ∧ j d ≠ 0 := by
  letI := i.toRingHom.toAlgebra
  let F := FractionRing R
  let f : F →+* K := IsFractionRing.lift (g := i.toRingHom) inj
  letI := f.toAlgebra
  letI : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap (g := i.toRingHom) (K := F) inj r).symm
  letI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
  letI : Algebra.FiniteType R D := Algebra.FiniteType.of_restrictScalars_finiteType k R D
  obtain ⟨j⟩ := generic dominant F K
  exact ⟨j.restrictScalars k,j.commutes,nonzero j inj hd hne⟩

theorem transfer [IsAlgClosed k] (j : D →ₐ[k] K) (l : S →ₐ[k] K)
    {ι σ : Type*} (x : ι → D) (y : ι → S) (g : σ → S)
    (d : D) (p : S)
    (eq : ∀ i, j (x i) = l (y i)) (hz : ∀ i, l (g i) = 0) (hn : j d ≠ 0)
    (test : ∀ (u : D →ₐ[k] k) (v : S →ₐ[k] k), (∀ i, u (x i) = v (y i)) →
      (∀ i, v (g i) = 0) → u d ≠ 0 → v p = 0) : l p = 0 := by
  let B := j.range ⊔ l.range
  letI : Algebra.FiniteType k B := B.fg_iff_finiteType.mp ((range_fg j).sup (range_fg l))
  let u := j.codRestrict B fun a => (le_sup_left : j.range ≤ B) ⟨a,rfl⟩
  let v := l.codRestrict B fun a => (le_sup_right : l.range ≤ B) ⟨a,rfl⟩
  have he : u d * v p = 0 := by
    apply nullstellensatz (k := k)
    intro f
    rw [map_mul]
    by_cases hx : f (u d) = 0
    · rw [hx,zero_mul]
    apply mul_eq_zero_of_right
    exact test (f.comp u) (f.comp v)
      (fun i => congrArg f (Subtype.ext (eq i)))
      (fun i => (congrArg f (show v (g i) = 0 from Subtype.ext (hz i))).trans (map_zero f)) hx
  exact congrArg Subtype.val ((mul_eq_zero.mp he).resolve_left
    (fun h => hn (congrArg Subtype.val h)))

end
end Commuting.Descent
