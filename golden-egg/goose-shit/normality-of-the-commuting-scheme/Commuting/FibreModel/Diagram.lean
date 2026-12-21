import Commuting.FibreModel.Cochains
import Commuting.Vanishing.Double
import Mathlib.Algebra.Module.Shrink

/-! The normalized Čech double complex of a finite ordered diagram of
cochain complexes. The empty intersection serves as augmentation
object. All nonempty intersections can be prescribed independently
of that object, by taking it to be zero. -/

namespace Commuting.FibreModel
open CategoryTheory
noncomputable section
universe u v

structure Diagram (R : Type u) (I : Type v) [CommRing R] where
  obj : Finset I → Koszul.Complex R
  res : ∀ s t : Finset I, s ⊆ t → (obj s ⟶ obj t)
  identity : ∀ s, res s s (Finset.Subset.refl s) = 𝟙 (obj s)
  comp : ∀ s t u (h : s ⊆ t) (g : t ⊆ u),
    res s t h ≫ res t u g = res s u (h.trans g)

namespace Diagram
variable {R : Type u} [CommRing R] {I : Type v} (P : Diagram R I)

def row (t : ℤ) : Nerve.{u,v,u} R I where
  M s := (P.obj s).X t
  res s s' h := ((P.res s s' h).f t).hom
  identity s x := by rw [P.identity]; rfl
  comp s s' s'' h g x := by rw [← P.comp s s' s'' h g]; rfl

def diff (t t' : ℤ) : (P.row t).Map (P.row t') where
  leg s := ((P.obj s).d t t').hom
  comm s s' h x := ConcreteCategory.congr_hom ((P.res s s' h).comm t t') x

theorem diff_diff (t t' t'' n : ℤ) (x : (P.row t).Cochains n) :
    (P.diff t' t'').cochains n ((P.diff t t').cochains n x) = 0 := by
  funext s
  exact ConcreteCategory.congr_hom ((P.obj s.val).d_comp_d t t' t'') (x s)

/-- Use an impossible cardinality in the columns to the left of zero. -/
def degree (q : ℤ) := if 0 ≤ q then q+1 else -1

def sign (R : Type u) [CommRing R] (q : ℤ) : R := if Even q then 1 else -1

theorem sign_next (q : ℤ) : sign R (q+1) = -sign R q := by
  by_cases h : Even q <;> simp [sign,Int.even_add_one,h]

variable [Fintype I]

/-- Shrink only the index universe. No restriction relates the
universe of the ring to that of the finite indexing set. -/
abbrev Term (i q : ℤ) := Shrink.{u} ((P.row (i-q)).Cochains (degree q))

def termIso (i q : ℤ) : P.Term i q ≃ₗ[R] (P.row (i-q)).Cochains (degree q) :=
  Shrink.linearEquiv R _

def identify (i q t n : ℤ) (ht : i-q=t) (hn : degree q=n) :
    P.Term i q ≃ₗ[R] (P.row t).Cochains n := by
  subst t n
  exact P.termIso i q

def vertical (i j q : ℤ) : P.Term i q →ₗ[R] P.Term j q :=
  (P.termIso j q).symm.toLinearMap.comp
    ((sign R q • (P.diff (i-q) (j-q)).cochains (degree q)).comp (P.termIso i q).toLinearMap)

theorem vertical_apply (i j q : ℤ) (x : P.Term i q) :
    P.termIso j q (P.vertical i j q x) =
      sign R q • (P.diff (i-q) (j-q)).cochains (degree q) (P.termIso i q x) :=
  (P.termIso j q).apply_symm_apply _

theorem identify_vertical (i j q t t' n : ℤ) (ht : i-q=t) (ht' : j-q=t')
    (hn : degree q=n) (x : P.Term i q) :
    P.identify j q t' n ht' hn (P.vertical i j q x) =
      sign R q • (P.diff t t').cochains n (P.identify i q t n ht hn x) := by
  subst t t' n
  exact P.vertical_apply _ _ _ _

theorem vertical_square (i j k q : ℤ) (x : P.Term i q) :
    P.vertical j k q (P.vertical i j q x) = 0 := by
  apply (P.termIso k q).injective
  rw [vertical_apply,vertical_apply,map_smul,P.diff_diff,smul_zero,smul_zero,map_zero]

def column (q : ℤ) : Koszul.Complex R :=
  CochainComplex.of (fun i : ℤ => ModuleCat.of R (P.Term i q))
    (fun i => ModuleCat.ofHom (P.vertical i (i+1) q))
    (fun i => ModuleCat.hom_ext (LinearMap.ext (P.vertical_square i _ _ q)))

theorem column_d (i j q : ℤ) (h : i+1=j) :
    (P.column q).d i j = ModuleCat.ofHom (P.vertical i j q) := by
  subst j
  exact CochainComplex.of_d _ _ _ _

def chart (i q t : ℤ) (hq : 0 ≤ q) (ht : t+q=i) :
    (P.column q).X i ≃ₗ[R] (P.row t).Cochains (q+1) :=
  P.identify _ _ _ _ (by omega) (if_pos hq)

theorem chart_vertical (i j q t t' : ℤ) (hq : 0 ≤ q) (ht : t+q=i)
    (ht' : t'+q=j) (h : i+1=j) (x : (P.column q).X i) :
    P.chart j q t' hq ht' ((P.column q).d i j x) =
      sign R q • (P.diff t t').cochains (q+1) (P.chart i q t hq ht x) := by
  rw [column_d _ _ _ _ h]
  exact P.identify_vertical i j q t t' _ (by omega) (by omega) (if_pos hq) x

theorem outside (q : ℤ) (h : q < 0 ∨ (Fintype.card I : ℤ) ≤ q) (i : ℤ) :
    Subsingleton ((P.column q).X i) := by
  constructor
  intro x y
  apply (P.termIso i q).injective
  funext s
  have hcard := Finset.card_le_univ s.val
  have hd := s.property
  unfold degree at hd
  split at hd <;> omega

end Diagram
end
end Commuting.FibreModel
