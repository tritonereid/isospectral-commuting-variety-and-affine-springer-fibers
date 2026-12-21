import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Algebra.Module.Submodule.Union

/-!
The spectrum of every linear combination determines a simultaneous orbit.
A finite union of proper subspaces cannot cover a vector space over an
infinite field. We use this once on the pencil and once on the dual Cartan.
-/

open Polynomial
namespace Commuting
noncomputable section

theorem uniform_subspace {k V W : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Finite W] (T : W → Submodule k V)
    (h : ∀ v, ∃ w, v ∈ T w) : ∃ w, ∀ v, v ∈ T w := by
  by_contra! hn
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T (by
    intro w he
    obtain ⟨x,hx⟩ := hn w
    exact hx (by rw [he]; trivial))
  obtain ⟨w,hw⟩ := h v
  exact hv w hw

variable {k V A R W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [CommRing A] [CommRing R] [Algebra k R] [Group W] [Fintype W]
    (f : A →+* R) (σ : W →* (R ≃+* R))

def orbitPoly (x : R) : R[X] := ∏ w, (X - C (σ w x))

theorem orbitPoly_monic (x : R) : (orbitPoly σ x).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem orbitPoly_eval (x : R) : (orbitPoly σ x).eval x = 0 := by
  rw [orbitPoly,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
  simp; exact sub_self x

theorem integral_orbit [Algebra A R] (x : R)
    (h : orbitPoly σ x ∈ lifts (algebraMap A R)) : IsIntegral A x := by
  obtain ⟨p,hp,_,hm⟩ := lifts_and_natDegree_eq_and_monic h (orbitPoly_monic σ x)
  exact ⟨p,hm,by rw [← eval_map,hp,orbitPoly_eval]⟩

variable {E : Type*} [CommRing E] [IsDomain E]

theorem orbit_point (j j' : R →+* E) (eq : j.comp f = j'.comp f)
    (x : R) (h : orbitPoly σ x ∈ lifts f) : ∃ w, j' x = j (σ w x) := by
  obtain ⟨p,hp,_,_⟩ := lifts_and_natDegree_eq_and_monic h (orbitPoly_monic σ x)
  have he : (orbitPoly σ x).map j = (orbitPoly σ x).map j' := by
    rw [← hp,map_map,map_map,eq]
  have hz : ((orbitPoly σ x).map j).eval (j' x) = 0 := by
    rw [he,orbitPoly,Polynomial.map_prod,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
    simp; exact sub_self (j' x)
  rw [orbitPoly,Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at hz
  obtain ⟨w,_,hw⟩ := hz
  exact ⟨w,by simpa [sub_eq_zero] using hw⟩

/-- A generating pair of families with characteristic polynomials
descending to the base for every member of the pencil. -/
structure Pencil (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [Algebra k R] where
  left : V →ₗ[k] R
  right : V →ₗ[k] R
  scalars : ∀ r : k, algebraMap k R r ∈ Set.range f
  fixed : ∀ w a, σ w (f a) = f a
  generates : ∀ U : Subring R, (∀ a, f a ∈ U) → (∀ v, left v ∈ U) →
    (∀ v, right v ∈ U) → ∀ r, r ∈ U
  descends : ∀ v (c d : k), orbitPoly σ (c • left v + d • right v) ∈ lifts f

namespace Pencil
variable {f σ} (H : Pencil f σ k V)

theorem integral [Algebra A R] (P : Pencil (algebraMap A R) σ k V) :
    Algebra.IsIntegral A R := by
  refine ⟨P.generates (integralClosure A R).toSubring
    (fun a => isIntegral_algebraMap) ?_ ?_⟩
  · intro v
    apply integral_orbit σ
    simpa using P.descends v 1 0
  · intro v
    apply integral_orbit σ
    simpa using P.descends v 0 1

variable (j j' : R →+* E) (eq : j.comp f = j'.comp f)

omit [IsDomain E] in
include H eq in
theorem agree_smul (w : W) (s : k) (x : R)
    (h : j' x = j (σ w x)) : j' (s • x) = j (σ w (s • x)) := by
  obtain ⟨a,ha⟩ := H.scalars s
  have he : j (f a) = j' (f a) := DFunLike.congr_fun eq a
  rw [Algebra.smul_def,← ha,map_mul,map_mul,H.fixed,map_mul,he,h]

variable [Infinite k]
include eq in
theorem pair (v : V) : ∃ w, j' (H.left v) = j (σ w (H.left v)) ∧
    j' (H.right v) = j (σ w (H.right v)) := by
  let u (z : k × k) := z.1 • H.left v + z.2 • H.right v
  let U (w : W) : Submodule k (k × k) := {
    carrier := {z | j' (u z) = j (σ w (u z))}
    zero_mem' := by simp [u]
    add_mem' := by
      intro x y hx hy
      change j' (u x) = _ at hx
      change j' (u y) = _ at hy
      change j' (u (x+y)) = _
      rw [show u (x+y) = u x + u y by simp [u,add_smul,add_add_add_comm],
        map_add j',map_add (σ w),map_add j,hx,hy]
    smul_mem' := by
      intro s x hx
      change j' (u (s • x)) = _
      rw [show u (s • x) = s • u x by simp [u,smul_add,smul_smul]]
      exact H.agree_smul j j' eq w s (u x) hx }
  obtain ⟨w,hw⟩ := uniform_subspace U (fun z =>
    orbit_point f σ j j' eq (u z) (H.descends v z.1 z.2))
  refine ⟨w,?_,?_⟩
  · have hx : j' (u (1,0)) = j (σ w (u (1,0))) := hw (1,0)
    simpa [u] using hx
  · have hx : j' (u (0,1)) = j (σ w (u (0,1))) := hw (0,1)
    simpa [u] using hx

include H eq in
theorem conjugate : ∃ w, ∀ x, j' x = j (σ w x) := by
  let U (w : W) : Submodule k V := {
    carrier := {v | j' (H.left v) = j (σ w (H.left v)) ∧
      j' (H.right v) = j (σ w (H.right v))}
    zero_mem' := by simp
    add_mem' := by
      rintro x y ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
      simp only [Set.mem_setOf_eq,map_add,h₁,h₂,h₃,h₄,and_self]
    smul_mem' := by
      rintro s x ⟨h₁,h₂⟩
      simp only [Set.mem_setOf_eq,map_smul]
      exact ⟨H.agree_smul j j' eq w s _ h₁,H.agree_smul j j' eq w s _ h₂⟩ }
  obtain ⟨w,hw⟩ := uniform_subspace U (H.pair j j' eq)
  refine ⟨w,H.generates (j'.eqLocus (j.comp (σ w).toRingHom)) ?_
    (fun v => (hw v).1) (fun v => (hw v).2)⟩
  intro a
  change j' (f a) = j (σ w (f a))
  rw [H.fixed]
  exact DFunLike.congr_fun eq.symm a
end Pencil
end
end Commuting
