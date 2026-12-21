import Commuting.Independent

/-! The homotopy for a variable uses its divided difference. No
division by integers or assumptions on the base ring are needed. -/
namespace Commuting.Excess
open MvPolynomial Koszul
noncomputable section
universe u
variable {R I : Type u} [CommRing R] (i : I)

abbrev Pol (R I : Type u) [CommRing R] := MvPolynomial I R

theorem divides (f : Pol R I) : ∃ g, X i * g = f - kill {i} f := by
  have h : f - kill {i} f ∈ Ideal.span {X i} := by
    rw [← Set.image_singleton,kill_ker,map_sub]
    have he : (kill (R := R) {i}).comp (kill {i}) = kill {i} := by
      ext j
      by_cases h : j = i <;> simp [kill,h]
    rw [← AlgHom.comp_apply,he,sub_self]
  exact (Ideal.mem_span_singleton.mp h).imp (fun _ h => h.symm)

def dropX : Pol R I →ₗ[R] Pol R I where
  toFun f := (divides i f).choose
  map_add' f g := by
    apply (isRegular_X (R := R) (n := i)).left
    dsimp only
    rw [mul_add,(divides i _).choose_spec,(divides i _).choose_spec,
      (divides i _).choose_spec,map_add,add_sub_add_comm]
  map_smul' r f := by
    apply (isRegular_X (R := R) (n := i)).left
    dsimp only
    rw [RingHom.id_apply,mul_smul_comm,(divides i _).choose_spec,(divides i _).choose_spec,
      map_smul,smul_sub]

theorem mul_dropX (f : Pol R I) : X i * dropX i f = f - kill {i} f :=
  (divides i f).choose_spec

theorem dropX_self (f : Pol R I) : dropX i (X i * f) = f := by
  apply (isRegular_X (n := i)).left
  dsimp only
  rw [mul_dropX,map_mul]
  simp [kill]

theorem dropX_other {j : I} (h : j ≠ i) (f : Pol R I) : dropX i (X j * f) = X j * dropX i f := by
  apply (isRegular_X (n := i)).left
  dsimp only
  rw [mul_dropX,mul_left_comm,mul_dropX,map_mul,mul_sub]
  simp [kill,h]

theorem kill_add (s : Set I) (f : Pol R I) : kill {i} (kill s f) = kill (insert i s) f := by
  have h : (kill (R := R) {i}).comp (kill s) = kill (insert i s) := by
    ext j
    by_cases he : j = i
    · subst j
      by_cases h : i ∈ s <;> simp [kill,h]
    · by_cases h : j ∈ s <;> simp [kill,h,he]
  exact DFunLike.congr_fun h f

theorem kill_empty (f : Pol R I) : kill (∅ : Set I) f = f := by
  have h : kill (R := R) (∅ : Set I) = AlgHom.id R _ := by ext; simp [kill]
  exact DFunLike.congr_fun h f

theorem kill_all (f : Pol R I) : kill Set.univ f = C (constantCoeff f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [kill]
  | add f g hf hg => rw [map_add,hf,hg,map_add,map_add]
  | mul_X f j _ => simp [kill]

end
end Commuting.Excess
