import Commuting.Scale
import Commuting.Normal

namespace Commuting
noncomputable section
variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]

/-- A subspace stable under one diagonal operator contains the fixed
part of each of its vectors when the remaining eigenvalues differ from 1. -/
theorem extract (T : A ≃ₐ[k] A) (V : Submodule k A) (stable : ∀ a ∈ V, T a ∈ V)
    (s : Finset ℕ) (weight : ℕ → k) (ne : ∀ i ∈ s, weight i ≠ 1)
    (x : A) (fixed : T x = x) (y : ℕ → A) (eigen : ∀ i ∈ s, T (y i) = weight i • y i)
    (mem : x + ∑ i ∈ s, y i ∈ V) : x ∈ V := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa using mem
  | @insert i s hi ih =>
    have hm := V.sub_mem (stable _ mem) (V.smul_mem (weight i) mem)
    rw [map_add,fixed,map_sum,smul_add,Finset.smul_sum,add_sub_add_comm,
      ← Finset.sum_sub_distrib,Finset.sum_insert hi,eigen i (Finset.mem_insert_self _ _),
      sub_self,zero_add] at hm
    have h := ih (fun j hj => ne j (Finset.mem_insert_of_mem hj))
      (x - weight i • x) (by rw [map_sub,map_smul,fixed])
      (fun j => T (y j) - weight i • y j) (by
        intro j hj
        rw [map_sub,map_smul,eigen j (Finset.mem_insert_of_mem hj),map_smul,
          smul_sub,smul_comm (weight i) (weight j)]) hm
    have hn := sub_ne_zero.mpr (ne i (Finset.mem_insert_self _ _)).symm
    rw [show x - weight i • x = (1 - weight i) • x by rw [sub_smul,one_smul]] at h
    simpa [smul_smul,hn] using V.smul_mem (1 - weight i)⁻¹ h

def values (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] :
    Submodule k A where
  carrier := {x | ∃ p : B →ₗ[A] A, p 1 = x}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,rfl⟩
  smul_mem' := by
    rintro c _ ⟨p,rfl⟩
    exact ⟨algebraMap k A c • p, (Algebra.smul_def c _).symm⟩

theorem stable_values (T : A ≃ₐ[k] A) (U : B ≃+* B)
    (comm : ∀ a, U (algebraMap A B a) = algebraMap A B (T a)) :
    ∀ a ∈ values k A B, T a ∈ values k A B := by
  rintro _ ⟨p,rfl⟩
  let q : B →ₗ[A] A := {
    toFun := fun b => T (p (U.symm b))
    map_add' := fun x y => by simp
    map_smul' := fun a b => by
      have eq : U.symm (algebraMap A B a) = algebraMap A B (T.symm a) := by
        apply U.injective
        rw [comm,T.apply_symm_apply,U.apply_symm_apply]
      rw [Algebra.smul_def,map_mul,eq,← Algebra.smul_def,map_smul,smul_eq_mul,
        map_mul,T.apply_symm_apply]; rfl }
  exact ⟨q,by change T (p (U.symm 1)) = _; rw [map_one]⟩

theorem retract_of_value {z : A} (hz : IsUnit z) (h : z ∈ values k A B) :
    ∃ p : B →ₗ[A] A, Function.LeftInverse p (algebraMap A B) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨u,hu⟩ := hz
  refine ⟨(↑(u⁻¹) : A) • p, fun a => ?_⟩
  change ↑(u⁻¹) * p (algebraMap A B a) = a
  rw [show algebraMap A B a = a • (1 : B) by simp [Algebra.smul_def],
    map_smul, smul_eq_mul, ← hu,mul_comm a,← mul_assoc,Units.inv_mul,one_mul]

variable {L ι : Type*} [LieRing L] [LieAlgebra k L] [Fintype ι] [CharZero k]
    (e : Module.Basis ι k L)

def two (k : Type*) [Field k] [CharZero k] : kˣ := Units.mk0 2 (two_ne_zero' k)

theorem two_injective : Function.Injective (fun n : ℕ => (two k : k)^n) := by
  intro i j h
  have he : (↑((2:ℕ)^i) : k) = (↑((2:ℕ)^j) : k) := by
    simpa [two] using h
  exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective (Nat.cast_injective he)

open DirectSum in
theorem extract_origin (V : Submodule k (Coord e))
    (stable : ∀ a ∈ V, dilation e (two k) (two k) a ∈ V) (z : Coord e) (hz : z ∈ V) :
    component (totalPiece e) 0 z ∈ V := by
  classical
  let d := decompose (totalPiece e) z
  by_cases h : 0 ∈ d.support
  · apply extract _ V stable (d.support.erase 0) (fun n => (two k : k)^n)
      (fun i hi h' => (Finset.mem_erase.mp hi).1
        (two_injective (k := k) (h'.trans (pow_zero _).symm))) _
      (by simpa using dilation_total e (two k) (d 0).property)
      (fun i => (d i : Coord e)) (fun i _ => dilation_total e _ (d i).property)
    change (d 0 : Coord e) + ∑ i ∈ d.support.erase 0, (d i : Coord e) ∈ V
    rw [Finset.add_sum_erase _ (fun i => (d i : Coord e)) h]
    dsimp only [d]
    rw [sum_support_decompose]; exact hz
  · have h0 : d 0 = 0 := DFinsupp.notMem_support_iff.mp h
    change (d 0 : Coord e) ∈ V
    rw [h0]; exact V.zero_mem
end
end Commuting
