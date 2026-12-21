import Commuting.Parameter.Projective
import Commuting.GiComparison
import Commuting.LocalCM
import Mathlib.RingTheory.Flat.Basic

/-! The commutative-algebra part of the alternative duality argument
in Gi, proof of 4.5.2. After a finite projection to a CM parameter ring,
projectivity of H⁰ implies maximal depth on the support. -/
namespace Commuting.Ginzburg.Parameter
open CategoryTheory RingTheory.Sequence
noncomputable section
universe u
variable {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
    [Algebra D R] [Algebra R S] [Algebra D S] [IsScalarTower D R S]
    [Module.Finite D R]

theorem depth_of_flat [Module.Flat D S] (cm : CohenMacaulay D) :
    Depth.MaximalCM R S := by
  letI := cm.1
  intro q hq n hn
  have h := Depth.all_primes cm.2
  obtain ⟨l,hl,hm,hr⟩ := h (q.comap (algebraMap D R)) (Ideal.comap_isPrime _ _) n
    (hn.trans (Depth.contraction q))
  refine ⟨l.map (algebraMap D R),by rw [List.length_map,hl],?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hm y hy
  · apply (isWeaklyRegular_map_algebraMap_iff S S _).mp
    rw [List.map_map]
    have eq : (algebraMap R S) ∘ (algebraMap D R) = (algebraMap D S) :=
      funext (fun d => (IsScalarTower.algebraMap_apply D R S d).symm)
    rw [eq]
    exact hr.of_flat

/-- This input does not assume any CM property of S, nor vanishing
of negative cohomology. The comparison with a geometric pushforward,
duality and positive vanishing still have to come from geometry. -/
structure Model (D S : Type u) [CommRing D] [CommRing S] [Algebra D S] where
  C : Koszul.Complex D
  positive : Positive C
  dual : Duality C
  identify : C.homology 0 ≅ ModuleCat.of D S

namespace Model
variable (M : Model D S)

include M in
theorem projective : Module.Projective D S := by
  letI := M.dual.projective M.positive
  exact Module.Projective.of_equiv M.identify.toLinearEquiv

include M in
theorem depth (cm : CohenMacaulay D) : Depth.MaximalCM R S := by
  letI := M.projective
  exact depth_of_flat cm

def rankOne (cm : CohenMacaulay D) (good : NormalInCodimOne R)
    (bir : Birational (algebraMap R S)) : RankOne R S :=
  ⟨good,M.depth cm,bir⟩

variable [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S]

def concentrated : Concentrated M.C S where
  vanish := M.dual.concentrated M.positive
  identify := M.identify

include M in
theorem parameter453 (cm : CohenMacaulay D) (good : NormalInCodimOne R)
    (bir : Birational (algebraMap R S)) :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (M.C.homology i)) ∧
    Nonempty (M.C.homology 0 ≅ ModuleCat.of D (Normalize.Ring R)) ∧
    Nonempty (S ≃ₐ[R] Normalize.Ring R) ∧ CohenMacaulay (Normalize.Ring R) :=
  affine453 M.concentrated (M.rankOne cm good bir)

end Model
end
end Commuting.Ginzburg.Parameter
