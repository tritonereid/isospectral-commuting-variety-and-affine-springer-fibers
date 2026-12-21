import Commuting.Smooth.Conjugacy

/-! The rank coefficient of the adjoint characteristic polynomial cuts
out exactly the complement of conjugates of regular Cartan elements. -/
namespace Commuting.Regular
open Module LieAlgebra LieSubalgebra Flag
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

omit [FiniteDimensional k L] in
theorem transported (f : L ≃ₗ⁅k⁆ L) (x y : L) : f y ∈ engel k (f x) ↔ y ∈ engel k x := by
  have he (n : ℕ) : ((ad k L (f x))^n) (f y) = f (((ad k L x)^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,
        ad_apply,ad_apply,LieEquiv.map_lie]
  simp only [mem_engel_iff,he,equiv_zero_iff]

theorem invariant (f : L ≃ₗ⁅k⁆ L) (x : L) :
    (ad k L (f x)).charpoly = (ad k L x).charpoly := by
  have e : ad k L (f x) = f.toLinearEquiv.conj (ad k L x) := by
    apply LinearMap.ext
    intro y
    change ⁅f x,y⁆ = f ⁅x,f.symm y⁆
    rw [LieEquiv.map_lie,LieEquiv.apply_symm_apply]
  rw [e,LinearEquiv.charpoly_conj]

variable [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]

include U E in
theorem to_regular {x : L} (hx : LieAlgebra.IsRegular k x) :
    Chamber.RegularSemisimple A H x := by
  letI : (engel k x).IsCartanSubalgebra := cartan hx
  obtain ⟨g,hg⟩ := conjugate U E H (engel k x)
  have mem : A.act g⁻¹ x ∈ H := (hg _).mpr (by rw [A.inv']; exact self_mem_engel k x)
  let a : H := ⟨A.act g⁻¹ x,mem⟩
  have he : A.act g a = x := A.inv' g x
  refine ⟨g,a,regular_of_engel H a ?_,he⟩
  ext y
  rw [← transported (A.act g),he,← hg]

include U E in
theorem dim_cartan : finrank k H = LieAlgebra.rank k L := by
  obtain ⟨x,hx⟩ := exists_isRegular k L
  obtain ⟨g,a,ha,rfl⟩ := to_regular U E H hx
  rw [LieAlgebra.isRegular_def,invariant] at hx
  have h := (isRegular_iff_finrank_engel_eq_rank k (a:L)).mp hx
  rwa [engel_eq H a ha] at h

include U E in
theorem criterion (x : L) : Chamber.RegularSemisimple A H x ↔ LieAlgebra.IsRegular k x := by
  refine ⟨?_,to_regular U E H⟩
  rintro ⟨g,a,ha,rfl⟩
  rw [LieAlgebra.isRegular_def,invariant,← LieAlgebra.isRegular_def,
    isRegular_iff_finrank_engel_eq_rank,engel_eq H a ha,dim_cartan U E H]

end
end Commuting.Regular
