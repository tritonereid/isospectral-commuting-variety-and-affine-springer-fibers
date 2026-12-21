import Commuting.GlobalDual.Transport
import Mathlib.LinearAlgebra.Determinant

/-! Evaluating the restriction of differential forms on a subspace V
and using complementary first-order bracket directions. -/
namespace Commuting.GlobalDual
open CategoryTheory Module
noncomputable section
universe u
variable {k L ι₀ V U : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] {e : Basis ι₀ k L} {Y : Koszul.Complex (Ambient ι₀ k)}
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    (ρ : Restriction e Y) (φ : Ambient ι₀ k →+* k) (j : V →ₗ[k] L)

structure Evaluation (r : ℕ) where
  out : low Y r →ₛₗ[φ] ↥(⋀[k]^r (Dual k V))
  kills : ∀ w : low Y (r+1), out (δ Y r w) = 0
  natural : ∀ α : Fin r → Dual k L, out (ρ.f r (ordered e α)) =
    exteriorPower.ιMulti k r (fun i => (α i).comp j)

structure Transverse (e : Basis ι₀ k L) where
  normal : Submodule k L
  projection : L →ₗ[k] V
  retract : ∀ u, projection (j u) = u
  ker : ∀ w ∈ normal, projection w = 0
  rank : finrank k normal + finrank k V = Fintype.card ι₀
  paths : ∀ w ∈ normal, Nonempty (Line e φ w)

namespace Evaluation
variable {ρ φ j} {r : ℕ} (q : Evaluation ρ φ j r)

def Eigen (u : Y ⟶ Y) (c : k) : Prop :=
  ∀ v : low Y r, Closed φ Y r v → q.out (negAction u r v) = c • q.out v

def pull (i : U →ₗ[k] V) : Evaluation ρ φ (j.comp i) r where
  out := (exteriorPower.map r i.dualMap).comp q.out
  kills z := by rw [LinearMap.comp_apply,q.kills,map_zero]
  natural α := by
    rw [LinearMap.comp_apply,q.natural,exteriorPower.map_apply_ιMulti]
    rfl

theorem eigen_pull {u : Y ⟶ Y} {c : k} (h : q.Eigen u c) (i : U →ₗ[k] V) :
    (q.pull i).Eigen u c := by
  intro v hv
  simp only [pull,LinearMap.comp_apply,h v hv,map_smul]

end Evaluation

variable {ρ φ j} (s : Transverse φ j e)
    (q : Evaluation ρ φ j (finrank k V))

include q s in
theorem transverse_seed [FiniteDimensional k V] (hφ : bracketIdeal e ≤ RingHom.ker φ) :
    ∃ l : List (Dual k L), l.length = finrank k V ∧
      (∀ a ∈ l, ∀ w ∈ s.normal, a w = 0) ∧
      DetectedAt φ q.Eigen l.length (ρ.value l) := by
  let b := (Module.finBasis k V).dualBasis
  let α : Fin (finrank k V) → Dual k L := fun i => (b i).comp s.projection
  have he : (fun i => (α i).comp j) = ⇑b := by
    funext i
    ext u
    exact congrArg (b i) (s.retract u)
  let f := exteriorPower.alternatingMapLinearEquiv b.det
  let μ : Detector φ Y (finrank k V) :=
    ⟨f.comp q.out,fun y => by rw [LinearMap.comp_apply,q.kills,map_zero]⟩
  have hd : DetectedAt φ q.Eigen _ (ρ.f _ (ordered e α)) := by
    refine ⟨μ,?_,fun u c hu => ?_⟩
    · change f (q.out _) ≠ 0
      rw [q.natural,he,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,b.det_self]
      exact one_ne_zero
    · change f (q.out _) = c * f (q.out _)
      rw [hu _ (ρ.ordered_closed φ hφ α),map_smul,smul_eq_mul]
  refine ⟨List.ofFn α,List.length_ofFn,?_,?_⟩
  · intro a ha w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    change b i (s.projection w) = 0
    rw [s.ker w hw,map_zero]
  suffices ∀ (l : List (Dual k L)) (m : ℕ) (v : Wedge ι₀ k m),
      l.length = m → word e l = v.val → DetectedAt φ q.Eigen m (ρ.f m v) →
      DetectedAt φ q.Eigen l.length (ρ.value l) from
    this _ _ _ List.length_ofFn (word_ofFn e α) hd
  intro l m v hm h hv
  subst m
  rw [Restriction.value,show wedge e l = v from Subtype.ext h]
  exact hv

include q s in
theorem transverse_top [FiniteDimensional k V] (hp : Perfect Y)
    (hφ : bracketIdeal e ≤ RingHom.ker φ) :
    ∃ α : Fin (Fintype.card ι₀) → Dual k L,
      DetectedAt φ q.Eigen _ (ρ.f _ (ordered e α)) := by
  obtain ⟨l,hl,ha,hv⟩ := transverse_seed s q hφ
  have aux (m : ℕ) (hm : m ≤ finrank k s.normal) :
      ∃ z : List (Dual k L), z.length = m ∧
        DetectedAt φ q.Eigen (z ++ l).length (ρ.value (z ++ l)) := by
    induction m with
    | zero => exact ⟨[],rfl,hv⟩
    | succ m ih =>
      obtain ⟨z,hz,hd⟩ := ih (by omega)
      obtain ⟨w,hn,he⟩ := direction s.normal z (by omega)
      obtain ⟨D⟩ := s.paths w w.property
      obtain ⟨ℓ,hℓ⟩ := normalize_form (k := k) hn
      refine ⟨ℓ :: z,by rw [List.length_cons,hz],ρ.push hp _ hd w D ?_ ℓ hℓ⟩
      intro a h
      rcases List.mem_append.mp h with h | h
      · exact he a h
      · exact ha a h w w.property
  obtain ⟨z,hz,h⟩ := aux _ le_rfl
  have hlen : (z ++ l).length = Fintype.card ι₀ := by rw [List.length_append,hz,hl,s.rank]
  rw [← hlen]
  exact ⟨(z ++ l).get,by rw [Restriction.value,wedge_eq] at h; exact h⟩

end
end Commuting.GlobalDual
