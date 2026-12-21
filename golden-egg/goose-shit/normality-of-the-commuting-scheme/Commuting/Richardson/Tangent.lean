import Commuting.Richardson.Etale
import Commuting.Richardson.Estimate
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The tangent vectors at the generic point come from derivations
on the algebraic closure of the function field. -/
namespace Commuting.Richardson
open MvPolynomial Module
noncomputable section
universe u
variable {k S K σ ι : Type u} [Field k] [Field K] [Algebra k K] (a : σ → K)

def values (k : Type u) [Field k] [Algebra k K] : Derivation k K K →ₗ[K] (σ → K) where
  toFun d i := d (a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype σ]

def directional (k : Type u) [Field k] [Algebra k K] (v : σ → K) :
    MvPolynomial σ k →ₗ[k] K where
  toFun p := grad a p ⬝ᵥ v
  map_add' p q := by rw [grad_add,add_dotProduct]
  map_smul' c p := by
    change grad a (c • p) ⬝ᵥ v = c • (grad a p ⬝ᵥ v)
    rw [Algebra.smul_def,grad_mul]
    change ((aeval a p) • grad a (C c) + (aeval a (C c)) • grad a p) ⬝ᵥ v = _
    rw [grad_C,smul_zero,zero_add,aeval_C,smul_dotProduct,smul_eq_mul,Algebra.smul_def]

theorem directional_X (k : Type u) [Field k] [Algebra k K] (v : σ → K) (i : σ) :
    directional a k v (X i) = v i := by
  classical
  change grad a (X i : MvPolynomial σ k) ⬝ᵥ v = _
  rw [grad_X,single_dotProduct,one_mul]

theorem directional_mul (v : σ → K) (p q : MvPolynomial σ k) :
    directional a k v (p*q) = aeval a p * directional a k v q + aeval a q * directional a k v p := by
  simp only [directional,LinearMap.coe_mk,AddHom.coe_mk,grad_mul,add_dotProduct,smul_dotProduct,
    smul_eq_mul,add_comm]

theorem chain (d : Derivation k K K) (p : MvPolynomial σ k) :
    d (aeval a p) = directional a k (values a k d) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C,Derivation.map_algebraMap]
    change 0 = grad a (C r) ⬝ᵥ _
    rw [grad_C,zero_dotProduct]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Derivation.leibniz,hp,directional_mul,directional_X,aeval_X]
    rfl

def Realizes (k : Type u) [Field k] [Algebra k K] : Prop :=
  ∀ v : σ → K, (∀ p : MvPolynomial σ k, aeval a p = 0 → directional a k v p = 0) →
    ∃ d : Derivation k K K, values a k d = v

theorem realizes [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]
    [Algebra.FormallyEtale S K] 
    (f : MvPolynomial σ k →ₐ[k] S) (hf : Function.Surjective f)
    (e : ∀ p, algebraMap S K (f p) = aeval a p) : Realizes a k := by
  intro v hv
  obtain ⟨d,hd⟩ := descend f hf (directional a k v)
    (fun p hp => hv p (by rw [← e,hp,map_zero])) (by
      intro p q
      rw [directional_mul,Algebra.smul_def,Algebra.smul_def,e,e])
  obtain ⟨D,hD⟩ := extend d
  refine ⟨D,funext fun i => ?_⟩
  have he := hD (f (X i))
  rwa [e,aeval_X,hd,directional_X] at he

theorem gradient_bound (h : Realizes a k) :
    Fintype.card σ ≤ finrank K (Gradients a k) + finrank K (LinearMap.range (values a k)) := by
  classical
  let e := dotProductEquiv K σ
  let G := (Gradients a k).map e.toLinearMap
  have le : G.dualCoannihilator ≤ LinearMap.range (values a k) := by
    intro v hv
    apply h
    intro p hp
    exact (Submodule.mem_dualCoannihilator _).mp hv (e (grad a p))
      ⟨grad a p,Submodule.subset_span ⟨p,hp,rfl⟩,rfl⟩
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq G
  have hg : finrank K G = finrank K (Gradients a k) :=
    (e.submoduleMap _).finrank_eq.symm
  rw [hg,Module.finrank_pi] at he
  exact he.ge.trans (Nat.add_le_add_left (Submodule.finrank_mono le) _)

theorem tangent_bound [Fintype ι] {g : ι → MvPolynomial σ k} (h : Generic a g)
    (hr : Realizes a k) :
    Fintype.card σ + finrank K (Relations a g) ≤
      Fintype.card ι + finrank K (LinearMap.range (values a k)) := by
  have := estimate h
  have := gradient_bound a hr
  omega
end
end Commuting.Richardson
