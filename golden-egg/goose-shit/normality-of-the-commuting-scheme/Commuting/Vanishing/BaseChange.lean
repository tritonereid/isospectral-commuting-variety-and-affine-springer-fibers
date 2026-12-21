import Commuting.Vanishing.Matrix
import Commuting.Vanishing.Double

/-! Perform the derived restriction in each Čech column. The
horizontal differential changes sign on the suspended summand. -/
namespace Commuting.Vanishing.Double
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] (D : Double R) (z : R)

abbrev base (q : ℤ) := Koszul.step z (D.col q)
abbrev split (q i : ℤ) := Cone.split (D.col q) z i

def horizontalStep (i j q r : ℤ) : (D.base z q).X i →ₗ[R] (D.base z r).X j :=
  (D.split z r j).symm.toLinearMap.comp
    (((-D.h (i+1) (j+1) q r).prodMap (D.h i j q r)).comp
      (D.split z q i).toLinearMap)

theorem horizontal_fst (i j q r : ℤ) (x : (D.base z q).X i) :
    (D.split z r j (D.horizontalStep z i j q r x)).1 =
      -D.h (i+1) (j+1) q r (D.split z q i x).1 := by
  rw [horizontalStep,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem horizontal_snd (i j q r : ℤ) (x : (D.base z q).X i) :
    (D.split z r j (D.horizontalStep z i j q r x)).2 =
      D.h i j q r (D.split z q i x).2 := by
  rw [horizontalStep,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

def step : Double R where
  col := D.base z
  h := D.horizontalStep z
  square := by
    rintro i j k q r s rfl rfl rfl rfl x
    apply (D.split z _ _).injective
    rw [map_zero]
    apply Prod.ext
    · rw [horizontal_fst,horizontal_fst,map_neg,neg_neg,D.square _ _ _ _ _ _ rfl rfl rfl rfl]
      rfl
    · rw [horizontal_snd,horizontal_snd,D.square _ _ _ _ _ _ rfl rfl rfl rfl]
      rfl
  anti := by
    rintro i j k q r rfl rfl rfl x
    apply (D.split z _ _).injective
    rw [map_add,map_zero]
    apply Prod.ext
    · change (D.split z _ _ _).1 + (D.split z _ _ _).1 = 0
      rw [Cone.fst_d,horizontal_fst,map_neg,neg_neg,horizontal_fst,Cone.fst_d,map_neg,neg_neg]
      exact D.anti _ _ _ _ _ rfl rfl rfl _
    · change (D.split z _ _ _).2 + (D.split z _ _ _).2 = 0
      rw [Cone.snd_d,horizontal_fst,horizontal_snd,horizontal_snd,Cone.snd_d,
        map_add,map_smul,smul_neg]
      rw [add_add_add_comm,neg_add_cancel,zero_add]
      exact D.anti _ _ _ _ _ rfl rfl rfl _

def tensor : List R → Double R
  | [] => D
  | x :: xs => (tensor xs).step x

theorem col_tensor (xs : List R) (q : ℤ) :
    (D.tensor xs).col q = Koszul.tensor (D.col q) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Koszul.step x ((D.tensor xs).col q) = Koszul.step x (Koszul.tensor (D.col q) xs)
    rw [ih]

theorem step_finite {b : ℤ} (h : D.FiniteCover b) : (D.step z).FiniteCover b := by
  intro q hq i
  letI := h q hq i
  letI := h q hq (i+1)
  exact (D.split z q i).injective.subsingleton

theorem tensor_finite (xs : List R) {b : ℤ} (h : D.FiniteCover b) :
    (D.tensor xs).FiniteCover b := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact step_finite _ x ih

end
end Commuting.Vanishing.Double
