import Commuting.DepthDrop

/-! Raising an associated prime after a regular cut, with a prescribed
upper bound. This argument uses saturation of cyclic submodules so that
the regular sequences can continue to be taken over the original ring. -/
namespace Commuting.Depth
open LinearMap Submodule
open scoped Pointwise
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev ann (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)

theorem ann_iff (x : M) (s : R) : s ∈ ann R x ↔ s • x = 0 := Iff.rfl

theorem ann_smul (x : M) (s : R) : ann R x ≤ ann R (s • x) := by
  intro t ht
  rw [ann_iff] at ht ⊢
  rw [smul_comm,ht,smul_zero]

variable (q : Ideal R) [hq : q.IsPrime]

theorem ann_smul_le (x : M) (h : ann R x ≤ q) (s : R) (hs : s ∉ q) :
    ann R (s • x) ≤ q := by
  intro a ha
  have has : a * s ∈ ann R x := by rw [ann_iff,mul_smul]; exact ha
  exact (hq.mem_or_mem (h has)).resolve_right hs

/-- The cyclic span after allowing denominators outside q. -/
def satCyclic (x : M) : Submodule R M where
  carrier := {y | ∃ s ∉ q, ∃ a : R, s • y = a • x}
  zero_mem' := ⟨1,hq.one_notMem,0,by simp⟩
  add_mem' := by
    rintro y z ⟨s,hs,a,ha⟩ ⟨t,ht,b,hb⟩
    refine ⟨s*t,hq.mul_notMem hs ht,t*a+s*b,?_⟩
    rw [smul_add,add_smul,mul_smul t a,mul_smul s b,← ha,← hb,
      ← mul_smul,← mul_smul,mul_comm t s]
  smul_mem' := by
    rintro r y ⟨s,hs,a,ha⟩
    exact ⟨s,hs,r*a,by rw [smul_comm,ha,mul_smul]⟩

theorem sat_self (x : M) : x ∈ satCyclic q x := ⟨1,hq.one_notMem,1,rfl⟩

theorem sat_grow (x y : M) {s r : R} (hs : s ∉ q) (hr : r ∈ q)
    (h : s • x = r • y) (hx : ann R x ≤ q) :
    satCyclic q x < satCyclic q y := by
  constructor
  · rintro z ⟨t,ht,a,ha⟩
    refine ⟨s*t,hq.mul_notMem hs ht,a*r,?_⟩
    rw [mul_smul,ha,smul_comm,h,mul_smul]
  · intro le
    obtain ⟨t,ht,a,ha⟩ := le (sat_self q y)
    have hmem : t*s-r*a ∈ ann R x := by
      rw [ann_iff,sub_smul,mul_smul,mul_smul,h,← ha,smul_comm,sub_self]
    exact hq.mul_notMem ht hs (by
      simpa using q.add_mem (hx hmem) (q.mul_mem_right a hr))

variable [IsNoetherianRing R]

/-- Find an associated prime containing the annihilator of a vector
while staying under a specified prime. -/
theorem associated_between (x : M) (hx : ann R x ≤ q) :
    ∃ p ∈ associatedPrimes R M, ann R x ≤ p ∧ p ≤ q := by
  obtain ⟨p,⟨lo,hi,y,rfl⟩,maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
      {p : Ideal R | ann R x ≤ p ∧ p ≤ q ∧ ∃ y : M, p = ann R y}
      ⟨_,le_rfl,hx,x,rfl⟩
  have eq (s : R) (hs : ann R (s • y) ≤ q) : ann R y = ann R (s • y) :=
    (ann_smul y s).eq_of_not_lt (maximal _ ⟨lo.trans (ann_smul y s),hs,s • y,rfl⟩)
  refine ⟨_,⟨⟨ne_top_of_le_ne_top hq.ne_top hi,?_⟩,y,rfl⟩,lo,hi⟩
  intro a b hab
  rw [or_iff_not_imp_right]
  intro hb
  have hbq : ann R (b • y) ≤ q := by
    intro s hs
    by_contra hn
    apply hb
    rw [eq s (ann_smul_le q y hi s hn),ann_iff,smul_comm]
    exact hs
  rw [eq b hbq,ann_iff,← mul_smul]
  exact hab

variable [Module.Finite R M]

/-- A maximal saturated cyclic submodule gives a witness that
survives passage to M/rM at q. -/
theorem survives {p : Ideal R} (hp : p ∈ associatedPrimes R M) (le : p ≤ q)
    {r : R} (hr : r ∈ q) (reg : IsSMulRegular M r) :
    ∃ y : QuotSMulTop r M, p ≤ ann R y ∧ ann R y ≤ q ∧ r ∈ ann R y := by
  obtain ⟨prime,z,hz⟩ := AssociatePrimes.mem_iff.mp hp
  obtain ⟨_,⟨x,hx,rfl⟩,maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R M)
      {U : Submodule R M | ∃ x : M, p = ann R x ∧ U = satCyclic q x}
      ⟨_,z,hz,rfl⟩
  let f := (r • (⊤ : Submodule R M)).mkQ
  refine ⟨f x,?_,?_,?_⟩
  · intro a ha
    have hax : a • x = 0 := (ann_iff x a).mp (hx ▸ ha)
    rw [ann_iff,← map_smul,hax,map_zero]
  · intro s hs
    by_contra hn
    rw [ann_iff,← map_smul] at hs
    unfold f at hs
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_smul_pointwise_iff_exists] at hs
    obtain ⟨y,_,hy⟩ := hs
    have hxq : ann R x ≤ q := hx ▸ le
    have hxy : ann R x = ann R y := by
      ext a
      rw [ann_iff,ann_iff]
      constructor
      · intro ha
        apply reg
        change r • (a • y) = r • (0 : M)
        rw [smul_comm,hy,smul_comm a s,ha,smul_zero,smul_zero]
      · intro ha
        have h : a*s ∈ p := by
          rw [hx,ann_iff,mul_smul,← hy,smul_comm,ha,smul_zero]
        exact (ann_iff x a).mp (hx ▸ ((prime.mem_or_mem h).resolve_right
          (fun h' => hn (le h'))))
    exact maximal _ ⟨y,hx.trans hxy,rfl⟩ (sat_grow q x y hn hr hy.symm hxq)
  · rw [ann_iff,← map_smul]
    unfold f
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_smul_pointwise_iff_exists]
    exact ⟨x,mem_top,rfl⟩

theorem raise_associated {p : Ideal R} (hp : p ∈ associatedPrimes R M) (le : p ≤ q)
    {r : R} (hr : r ∈ q) (reg : IsSMulRegular M r) :
    ∃ p' ∈ associatedPrimes R (QuotSMulTop r M), p < p' ∧ p' ≤ q := by
  obtain ⟨y,lo,hi,mem⟩ := survives q hp le hr reg
  obtain ⟨p',hp',lo',hi'⟩ := associated_between q y hi
  exact ⟨p',hp',⟨lo.trans lo',fun le' =>
    avoids_of_regular p (le' (lo' mem)) reg hp le_rfl⟩,hi'⟩

end
end Commuting.Depth
