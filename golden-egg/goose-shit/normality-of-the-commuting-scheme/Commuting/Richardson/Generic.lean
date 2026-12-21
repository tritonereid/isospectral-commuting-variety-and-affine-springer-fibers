import Commuting.Richardson.Tangent

/-! It suffices to test polynomial vanishing at generic points over
algebraically closed fields where all tangent vectors are realized. -/
namespace Commuting.Richardson
open MvPolynomial
noncomputable section
universe u
variable {k σ ι : Type u} [Field k] [CharZero k] [Fintype σ]
    (g : ι → MvPolynomial σ k) (p : MvPolynomial σ k)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem radical_of_generic (h : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    [CharZero K] (a : σ → K), Generic a g → Realizes a k → aeval a p = 0) :
    p ∈ (Ideal.span (Set.range g)).radical := by
  rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
  intro P hP
  haveI : P.IsPrime := hP.1.1
  let S := MvPolynomial σ k ⧸ P
  let F := FractionRing S
  let K := AlgebraicClosure F
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.FormallyEtale S K := etale_closure S
  have hin : Function.Injective (algebraMap S K) :=
    (algebraMap F K).injective.comp (IsFractionRing.injective S F)
  let f := Ideal.Quotient.mkₐ k P
  let a : σ → K := fun i => algebraMap S K (f (X i))
  have he : (IsScalarTower.toAlgHom k S K).comp f = aeval a := by
    apply algHom_ext
    intro i
    rw [aeval_X]; rfl
  have eq (q : MvPolynomial σ k) : algebraMap S K (f q) = aeval a q := DFunLike.congr_fun he q
  have iff_mem (q : MvPolynomial σ k) : aeval a q = 0 ↔ q ∈ P := by
    rw [← eq,map_eq_zero_iff _ hin]; exact Ideal.Quotient.eq_zero_iff_mem
  have gen : Generic a g := by
    have hk : RingHom.ker (aeval a : MvPolynomial σ k →ₐ[k] K) = P :=
      Ideal.ext fun q => (RingHom.mem_ker.trans (iff_mem q))
    rwa [Generic,hk]
  exact (iff_mem p).mp (h K a gen (realizes a f Ideal.Quotient.mk_surjective eq))

end
end Commuting.Richardson
