import Commuting.Vanishing.Truncation
import Commuting.Vanishing.Section
import Commuting.Vanishing.Merge
import Mathlib.Data.Int.Interval

/-! The vanishing criterion on a finite affine cover, with no
finiteness hypotheses on cohomology or terms. -/
namespace Commuting.Vanishing.Double
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (D : Double R)

/-- Degree zero is the last possible term of the vertical Koszul complex. -/
def Nonpositive := ∀ i q : ℤ, q < i → Subsingleton ((D.col q).X i)

theorem bounded {b : ℤ} (hb : D.FiniteCover b) (hn : D.Nonpositive) :
    Above D.total b := by
  intro i hi
  apply (exact_iff D.total i).mpr
  intro x _
  have he : x = 0 := by
    change (x : D.group i) = 0
    funext q
    by_cases h : q < i
    · letI := hn i q h
      exact Subsingleton.elim _ _
    letI := hb q (Or.inr (by omega)) i
    exact Subsingleton.elim _ _
  rw [he]
  exact zero_mem _

structure Compatible (xs : List R) where
  localCut : ∀ q, Weights (D.col q) xs
  natural : ∀ i j q r n, i+1=j → q+1=r → ∀ x,
    (localCut r).cut j n (D.h i j q r x) = D.h i j q r ((localCut q).cut i n x)

namespace Compatible
variable {D} {xs : List R} (W : D.Compatible xs)

def weights {b : ℤ} (hb : D.FiniteCover b) : Weights D.total xs where
  cut i n := {
    toFun := fun x q => (W.localCut q).cut i n (x q)
    map_zero' := funext fun q => map_zero _
    map_add' := fun x y => funext fun q => map_add _ (x q) (y q) }
  zero i x := funext fun q => (W.localCut q).zero i _
  full i x := by
    choose f hf using fun q => (W.localCut q).full i (x q)
    refine ⟨(Finset.Ico 0 b).sup f,fun m hm => ?_⟩
    funext q
    by_cases h : q < 0 ∨ b ≤ q
    · letI := hb q h i
      exact Subsingleton.elim _ _
    exact hf q m ((Finset.le_sup (f := f) (Finset.mem_Ico.mpr (by omega))).trans hm)
  shift i n y hy x := funext fun q => (W.localCut q).shift i n y hy (x q)
  chain i j n hij x := by
    rw [D.total_d i j hij]
    funext q
    change (W.localCut q).cut j n (D.diff i j x q) =
      D.diff i j (fun r => (W.localCut r).cut i n (x r)) q
    rw [diff_apply,diff_apply,map_add,(W.localCut q).chain i j n hij,
      W.natural i j _ q n hij (by omega)]

end Compatible

variable (xs : List R)

theorem positive_total (b : ℤ) (hb : D.FiniteCover b) (hn : D.Nonpositive)
    (weights : D.Compatible xs) (h : Positive (D.tensor xs).total) : Positive D.total := by
  refine (weights.weights hb).positive b (D.bounded hb hn) (fun i hi => ?_)
  exact (h i hi).of_iso ((homologyFunctor _ _ i).mapIso (D.tensorIso xs).symm)

/-- Only differential forms on the first resolution occur in the
remaining geometric vanishing hypothesis. -/
theorem positive_of_nakano (b : ℤ) (hb : D.FiniteCover b) (hn : D.Nonpositive)
    (weights : D.Compatible xs)
    {d : ℕ} {Ω : ℕ → Koszul.Complex S}
    (geometric : Excess (D.tensor xs) d Ω) (h : Nakano d Ω) : Positive D.total :=
  D.positive_total xs b hb hn weights (geometric.positive h)

end
end Commuting.Vanishing.Double
