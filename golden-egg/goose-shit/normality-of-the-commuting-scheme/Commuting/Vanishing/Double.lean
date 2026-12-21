import Commuting.Vanishing.Origin

/-! A total complex in which q is Čech degree and i is total
cohomological degree. The vertical degree is i-q. The sign in the
vertical differential can be chosen as (-1)^q, keeping ordinary
restriction maps in the horizontal differential. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex
noncomputable section
universe u

structure Double (R : Type u) [CommRing R] where
  col : ℤ → Koszul.Complex R
  h : ∀ i j q r : ℤ, (col q).X i →ₗ[R] (col r).X j
  square : ∀ i j k q r s : ℤ, i+1=j → j+1=k → q+1=r → r+1=s →
    ∀ x, h j k r s (h i j q r x) = 0
  anti : ∀ i j k q r : ℤ, i+1=j → j+1=k → q+1=r →
    ∀ x, (col r).d j k (h i j q r x) + h j k q r ((col q).d i j x) = 0

namespace Double
variable {R : Type u} [CommRing R] (D : Double R)

abbrev group (i : ℤ) := ∀ q : ℤ, (D.col q).X i

def diff (i j : ℤ) : D.group i →ₗ[R] D.group j where
  toFun x q := (D.col q).d i j (x q) + D.h i j (q-1) q (x (q-1))
  map_add' x y := funext fun q => by
    simp only [Pi.add_apply,map_add]
    abel
  map_smul' a x := funext fun q => by
    simp only [Pi.smul_apply,map_smul,smul_add,RingHom.id_apply]

theorem diff_apply (i j q : ℤ) (x : D.group i) :
    D.diff i j x q = (D.col q).d i j (x q) + D.h i j (q-1) q (x (q-1)) := rfl

theorem diff_diff (i j k : ℤ) (h : i + 1 = j) (h' : j + 1 = k) (x : D.group i) :
    D.diff j k (D.diff i j x) = 0 := by
  funext q
  have he : (D.col q).d j k ((D.col q).d i j (x q)) = 0 :=
    ConcreteCategory.congr_hom ((D.col q).d_comp_d i j k) (x q)
  rw [diff_apply,diff_apply,diff_apply,map_add,map_add,he,
    D.square i j k _ _ _ h h' (by omega) (by omega),zero_add,add_zero]
  exact D.anti i j k _ _ h h' (by omega) _

def total : Koszul.Complex R :=
  CochainComplex.of (fun i : ℤ => ModuleCat.of R (D.group i))
    (fun i => ModuleCat.ofHom (D.diff i (i+1)))
    (fun i => ModuleCat.hom_ext (LinearMap.ext (D.diff_diff i _ _ rfl rfl)))

theorem total_d (i j : ℤ) (h : i + 1 = j) : D.total.d i j = ModuleCat.ofHom (D.diff i j) := by
  subst j
  exact CochainComplex.of_d _ _ _ _

theorem exact_total (i j k : ℤ) (h : i + 1 = j) (h' : j + 1 = k) :
    Limits.IsZero (D.total.homology j) ↔ ∀ x : D.group j, D.diff j k x = 0 →
      ∃ y : D.group i, D.diff i j y = x := by
  rw [← exactAt_iff_isZero_homology,exactAt_iff' D.total i j k (by simp; omega) (by simpa),
    ShortComplex.moduleCat_exact_iff]
  change (∀ x : D.total.X j, D.total.d j k x = 0 → ∃ y, D.total.d i j y = x) ↔ _
  rw [D.total_d _ _ h,D.total_d _ _ h']
  rfl

/-- The first page horizontal arrows (before taking the vertical
quotient), with arbitrary total and Čech indices. -/
def onCycles (i j q r : ℤ) (hi : i+1=j) (hq : q+1=r) :
    Z (D.col q) i →ₗ[R] Z (D.col r) j :=
  ((D.h i j q r).comp (Z (D.col q) i).subtype).codRestrict _ (by
    intro x
    subst j
    have he := D.anti i _ _ q r rfl rfl hq x.val
    have hz : (D.col q).d i (i+1) x.val = 0 := x.property
    rw [hz,map_zero,add_zero] at he
    exact he)

/-- Decreasing filtration by minimal Čech degree, for a finite cover. -/
def FiniteCover (b : ℤ) :=
  ∀ q : ℤ, q < 0 ∨ b ≤ q → ∀ i : ℤ, Subsingleton ((D.col q).X i)

end Double
end
end Commuting.Vanishing
