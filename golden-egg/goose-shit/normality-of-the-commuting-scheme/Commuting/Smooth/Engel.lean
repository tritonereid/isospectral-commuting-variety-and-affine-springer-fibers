import Commuting.Reductive.Diagonal
import Commuting.Roots.Regular
import Mathlib.Algebra.Lie.CartanExists

/-! Relating the regular semisimple open to mathlib's characteristic
polynomial definition of LieAlgebra.IsRegular. -/
namespace Commuting.Regular
open Module LieAlgebra LieSubalgebra Flag
noncomputable section
variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The minimal Engel argument in mathlib's Cartan existence proof,
applied to a prescribed regular point. -/
theorem cartan [Infinite k] {x : L} (hx : LieAlgebra.IsRegular k x) :
    (engel k x).IsCartanSubalgebra := by
  refine ⟨?_,normalizer_engel _ _⟩
  apply isNilpotent_of_forall_le_engel
  let E : {engel k z | z ∈ engel k x} := ⟨engel k x,x,self_mem_engel k x,rfl⟩
  have hm : IsMin E := by
    rintro ⟨_,y,_,rfl⟩ h
    have le := rank_le_finrank_engel k y
    rw [← (isRegular_iff_finrank_engel_eq_rank k x).mp hx] at le
    have he : engel k y = engel k x :=
      LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le h le)
    exact he.ge
  have h := engel_isBot_of_isMin ((Cardinal.nat_lt_aleph0 _).le.trans
    (Cardinal.infinite_iff.mp ‹Infinite k›)) (engel k x) E le_rfl hm
  exact fun y hy => @h ⟨engel k y,y,hy,rfl⟩

variable [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]

theorem power_kill {x y : L} (hx : LieAlgebra.IsRegular k x) {n : ℕ}
    (h : ((ad k L x)^n) y = 0) : ⁅x,y⁆ = 0 := by
  let H := engel k x
  letI : H.IsCartanSubalgebra := cartan hx
  exact zero_on_cartan H (Reductive.diagonal H) (self_mem_engel _ _)
    ((mem_engel_iff k x y).mpr ⟨n,h⟩)

variable (H : LieSubalgebra k L) [H.IsCartanSubalgebra] (a : H)

theorem le_engel : H ≤ engel k (a : L) := by
  intro y hy
  rw [mem_engel_iff]
  exact ⟨1,by rw [pow_one,ad_apply,zero_on_cartan H (Reductive.diagonal H) a.property hy]⟩

theorem preimage (ha : Flag.Regular H a) {y : L} (hy : ⁅(a:L),y⁆ ∈ H) : y ∈ H := by
  have eq := Flag.centralizer (Reductive.diagonal H) a ha
  apply (show H.normalizer ≤ H by rw [IsCartanSubalgebra.self_normalizing])
  rw [mem_normalizer_iff]
  intro z hz
  apply (eq _).mp
  rw [leibniz_lie,zero_on_cartan H (Reductive.diagonal H) a.property hz,
    lie_zero,zero_on_cartan H (Reductive.diagonal H) hy hz]
  simp

theorem engel_eq (ha : Flag.Regular H a) : engel k (a : L) = H := by
  refine le_antisymm ?_ (le_engel H a)
  intro y hy
  obtain ⟨n,h⟩ := (mem_engel_iff _ _ _).mp hy
  clear hy
  induction n generalizing y with
  | zero => rw [pow_zero,Module.End.one_apply] at h; rw [h]; exact H.zero_mem
  | succ n ih =>
    apply preimage H a ha
    apply ih
    rwa [pow_succ,Module.End.mul_apply] at h

theorem regular_of_engel (he : engel k (a:L) = H) : Flag.Regular H a := by
  intro α hn
  obtain ⟨z,hz,hne⟩ := α.val.exists_ne_zero
  have h : z ∈ H := by
    rw [← he,mem_engel_iff]
    exact ⟨1,by rw [pow_one,ad_apply,Reductive.diagonal H hz a,hn,zero_smul]⟩
  apply α.property
  funext b
  have hb := zero_on_cartan H (Reductive.diagonal H) b.property h
  rw [Reductive.diagonal H hz b] at hb
  exact (smul_eq_zero.mp hb).resolve_right hne
end
end Commuting.Regular
