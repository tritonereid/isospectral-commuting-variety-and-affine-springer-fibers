import Commuting.Many
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Matrix.Mul

namespace Commuting.Koszul
open MvPolynomial RingTheory.Sequence
noncomputable section
variable {R ι : Type*} [CommRing R]

open Classical in
/-- Killing any subset of the variables is a retraction. -/
def kill (s : Set ι) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (fun i => if i ∈ s then 0 else X i)

theorem kill_ker (s : Set ι) (p : MvPolynomial ι R) :
    p ∈ Ideal.span (X '' s) ↔ kill s p = 0 := by
  classical
  constructor
  · suffices Ideal.span (X '' s) ≤ RingHom.ker (kill (R := R) s) from fun h => this h
    rw [Ideal.span_le]
    rintro _ ⟨i,hi,rfl⟩
    simp [RingHom.mem_ker,kill,hi]
  · let q := Ideal.Quotient.mkₐ R (Ideal.span (X '' s) : Ideal (MvPolynomial ι R))
    have eq : q = q.comp (kill s) := by
      ext i : 1
      rw [AlgHom.comp_apply,kill,aeval_X]
      split
      · rename_i hi
        rw [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_image_of_mem _ hi))
      · rfl
    intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [eq,AlgHom.comp_apply,hp,map_zero]

/-- Coordinate equations are regular even over a non-reduced coefficient ring. -/
theorem independent (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial ι R) (l.map (X (R := R))) := by
  classical
  constructor
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have fresh : l[i] ∉ l.take i := by
    intro h
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take] at h
    have := hl.getElem_inj_iff.mp h
    rw [List.length_take] at hj
    omega
  rw [List.getElem_map,← List.map_take]
  have e : Ideal.ofList ((l.take i).map X) =
      (Ideal.span (X '' {j | j ∈ l.take i}) : Ideal (MvPolynomial ι R)) := by
    apply congrArg Ideal.span
    exact Set.ext fun _ => List.mem_map
  rw [e,show ∀ I : Ideal (MvPolynomial ι R), I • (⊤ : Ideal (MvPolynomial ι R)) = I from Ideal.mul_top]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro p hp
  rw [smul_eq_mul,kill_ker,map_mul] at hp
  have eq : kill {j | j ∈ l.take i} (X l[i] : MvPolynomial ι R) = X l[i] := by
    simp [kill,fresh]
  rw [eq] at hp
  rw [kill_ker]
  exact (isRegular_X (n := l[i])).left (hp.trans (mul_zero _).symm)

variable [Fintype ι]

/-- The transverse component of the bracket for matrix M = ad x on g/b. -/
def transverse (M : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j, C (M i j) * X j

def change (M : Matrix ι ι R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (transverse M)

theorem change_comp (M N : Matrix ι ι R) :
    (change N).comp (change M) = change (M*N) := by
  ext i : 1
  simp only [AlgHom.comp_apply,change,aeval_X,transverse,map_sum,map_mul,aeval_C,
    Matrix.mul_apply,algebraMap_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

theorem change_one : change (1 : Matrix ι ι R) = AlgHom.id R _ := by
  ext i : 1
  simp [change,transverse,Matrix.one_apply,ite_mul]

def coordinates (U : (Matrix ι ι R)ˣ) : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  AlgEquiv.ofAlgHom (change U) (change (↑U⁻¹))
    (by rw [change_comp,Units.inv_mul,change_one]) (by rw [change_comp,Units.mul_inv,change_one])

theorem transverse_regular (U : (Matrix ι ι R)ˣ) (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial ι R) (l.map (transverse (U : Matrix ι ι R))) := by
  let e := (coordinates U).toRingEquiv
  have h : IsWeaklyRegular (MvPolynomial ι R) ((l.map X).map e) :=
    (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv) (as := l.map X) (bs := (l.map X).map e)
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
        (fun r _ x => map_mul e r x)))).mp (independent l hl)
  have eq : e ∘ X = transverse U := funext fun i => aeval_X _ i
  rwa [List.map_map,eq] at h

/-- The ideals (M z) and (z) coincide on the sheet, as ideals. -/
theorem transverse_ideal (U : (Matrix ι ι R)ˣ) :
    Ideal.span (Set.range (transverse (U : Matrix ι ι R))) =
      (Ideal.span (Set.range X) : Ideal (MvPolynomial ι R)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self j)))
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have eq : change (U : Matrix ι ι R) (transverse (↑U⁻¹ : Matrix ι ι R) i) = X i := by
      have he := DFunLike.congr_fun (change_comp (↑U⁻¹ : Matrix ι ι R) (↑U)) (X i)
      rw [AlgHom.comp_apply,Units.inv_mul,change_one,AlgHom.id_apply] at he
      simpa only [change,aeval_X] using he
    rw [← eq]
    unfold transverse
    rw [map_sum]
    apply Ideal.sum_mem
    intro j _
    rw [map_mul,change,aeval_X]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

/-- The local calculation in Lemma 2 with all normal coordinates. -/
theorem sheet_quasi (U : (Matrix ι ι R)ˣ) (K : Complex (MvPolynomial ι R))
    [∀ i, Module.Flat (MvPolynomial ι R) (K.X i)] :
    QuasiIso (project K ((Finset.univ : Finset ι).toList.map (transverse U))) :=
  lemmaTwo K _ (transverse_regular U _ (Finset.nodup_toList _))

end
end Commuting.Koszul
