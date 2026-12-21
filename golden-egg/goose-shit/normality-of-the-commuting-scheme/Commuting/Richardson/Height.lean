import Commuting.PolynomialCM
import Commuting.AllPrimes
import Mathlib.RingTheory.Nakayama

/-! The height count at a rational point. We will apply it after
extending the base field to place the generic point at a closed point. -/
namespace Commuting.Richardson
open MvPolynomial
noncomputable section
variable {K σ : Type*} [Field K] (a : σ → K)

abbrev m := vanishingIdeal K {a}

theorem eval_zero (p : MvPolynomial σ K) : p ∈ m a ↔ aeval a p = 0 :=
  mem_vanishingIdeal_singleton_iff a p

theorem coord_mem (i : σ) : diffVar a i ∈ m a := by simp [diffVar]

variable [Fintype σ]

theorem point_height : Fintype.card σ ≤ (m a).height.toNat := by
  classical
  let R := MvPolynomial σ K
  have h : Depth.AtLeast (m a) R (Fintype.card σ) := by
    refine ⟨Finset.univ.toList.map (diffVar a),by simp,?_,sequence_regular a _
      (Finset.nodup_toList _)⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact coord_mem a i
  have hb : (⊥ : Ideal R) ∈ associatedPrimes R R := by
    refine ⟨Ideal.bot_prime,1,?_⟩
    ext x
    rw [Ideal.mem_bot,LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,smul_eq_mul,mul_one]
  exact le_trans (Nat.le_add_left _ _) (Depth.height_bound (m a) h hb bot_le)

theorem equations {ι : Type*} [Fintype ι] (g : ι → MvPolynomial σ K)
    (h : m a ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    Fintype.card σ ≤ Fintype.card ι := by
  let I := Ideal.span (Set.range g)
  have b := I.height_le_spanRank_toENat_of_mem_minimal_primes (m a) h
  rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr (IsNoetherian.noetherian I),map_natCast] at b
  have he : (I.spanFinrank : ENat) ≤ Fintype.card ι := by
    apply (Submodule.spanFinrank_span_le_encard _).trans
    simpa using Set.encard_image_le g Set.univ
  exact (point_height a).trans (by simpa using ENat.toNat_le_toNat (b.trans he) (ENat.coe_lt_top _).ne)

end
end Commuting.Richardson
