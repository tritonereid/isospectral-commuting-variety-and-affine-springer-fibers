import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Module.Projective

/-! The basis of an exterior power, indexed by strictly increasing
tuples. In particular the terms of the bracket Koszul complex are
projective over the polynomial base. -/
namespace Commuting.GlobalDual
open Module exteriorPower
noncomputable section
variable {A M N I : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [LinearOrder I] (b : Basis I A M) (n : ℕ)

def blade (s : Fin n ↪o I) : ↥(⋀[A]^n M) := ιMulti A n (b ∘ s)

theorem ext_blades (u v : ↥(⋀[A]^n M) →ₗ[A] N)
    (h : ∀ s, u (blade b n s) = v (blade b n s)) : u = v := by
  apply exteriorPower.linearMap_ext
  apply b.ext_alternating
  intro i hi
  let σ := Tuple.sort i
  let a : Fin n ↪o I := OrderEmbedding.ofStrictMono (i ∘ σ)
    ((Tuple.monotone_sort i).strictMono_of_injective (hi.comp σ.injective))
  let f := u.compAlternatingMap (ιMulti A n)
  let g := v.compAlternatingMap (ιMulti A n)
  change f (b ∘ i) = g (b ∘ i)
  rw [f.map_congr_perm _ σ,g.map_congr_perm _ σ]
  exact congrArg (fun z => Equiv.Perm.sign σ • z) (h a)

theorem span_blades : ⊤ ≤ Submodule.span A (Set.range (blade b n)) := by
  let p := Submodule.span A (Set.range (blade b n))
  have he : p.mkQ = 0 := by
    apply ext_blades b n
    intro s
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨s,rfl⟩)
  intro x _
  exact (Submodule.Quotient.mk_eq_zero _).mp (show p.mkQ x = 0 by rw [he]; rfl)

theorem independent_blades : LinearIndependent A (blade b n) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let l := pairingDual A M n (ιMulti A n (b.coord ∘ i))
  have h : ∀ ⦃a d⦄, a ≠ d → b.coord a (b d) = 0 := by
    intro a d had
    simp [Basis.coord_apply,had.symm]
  have h₁ : l (blade b n i) = 1 :=
    pairingDual_apply_apply_eq_one b b.coord (by simp [Basis.coord_apply]) h _ _
  have hn (j : Fin n ↪o I) (hj : j ≠ i) : l (blade b n j) = 0 :=
    pairingDual_apply_apply_eq_one_zero b b.coord h _ _ _ hj.symm
  have he := congrArg l hc
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi,map_smul,h₁,smul_eq_mul,mul_one] at he
  · exact he
  · intro j _ hj
    rw [map_smul,hn j hj,smul_zero]

def wedgeBasis : Basis (Fin n ↪o I) A (⋀[A]^n M) :=
  Basis.mk (independent_blades b n) (span_blades b n)

include b in
theorem wedge_projective : Module.Projective A (⋀[A]^n M) := by
  letI := Module.Free.of_basis (wedgeBasis b n)
  infer_instance

end
end Commuting.GlobalDual
