import Commuting.Koszul
import Mathlib.Data.Fin.Parity

/-! A Čech–Koszul totalization.  In total degree i, the q-th component
has exterior degree q−i. The sign on the Čech differential is (-1)^i.
This convention makes each Cartan layer a literal cochain shift. -/
namespace Commuting.V2
open CategoryTheory
noncomputable section
universe u
variable {R : Type u} [CommRing R]

structure Double (R : Type u) [CommRing R] where
  A : ℕ → ModuleCat.{u} R
  E : ∀ q, ℤ → Submodule R (A q)
  v : ∀ q, A q →ₗ[R] A q
  face : ∀ {q}, Fin (q+2) → A q →ₗ[R] A (q+1)
  vv : ∀ q x, v q (v q x) = 0
  vf : ∀ {q} (i : Fin (q+2)) x, v (q+1) (face i x) = face i (v q x)
  ff : ∀ {q} (i : Fin (q+3)) (j : Fin (q+2)) x,
    face (i.succAbove j) (face (j.predAbove i) x) = face i (face j x)
  vert : ∀ {q p} {x : A q}, x ∈ E q p → v q x ∈ E q (p-1)
  horiz : ∀ {q p} (i : Fin (q+2)) {x : A q}, x ∈ E q p → face i x ∈ E (q+1) p

namespace Double
variable (D : Double R)

abbrev All := ∀ q, D.A q

def alt (q : ℕ) : D.A q →ₗ[R] D.A (q+1) :=
  ∑ i : Fin (q+2), (-1:R) ^ (i:ℕ) • D.face i

theorem alt_apply (q : ℕ) (x : D.A q) :
    D.alt q x = ∑ i : Fin (q+2), (-1:R) ^ (i:ℕ) • D.face i x := by
  simp only [alt,LinearMap.sum_apply,LinearMap.smul_apply]

theorem alt_sq (q : ℕ) (x : D.A q) : D.alt (q+1) (D.alt q x) = 0 := by
  rw [D.alt_apply (q+1)]
  simp only [alt_apply,map_sum,map_smul,Finset.smul_sum,smul_smul,← pow_add]
  rw [← Fintype.sum_prod_type']
  let g : Fin (q+3) × Fin (q+2) → Fin (q+3) × Fin (q+2) :=
    fun (i,j) => (i.succAbove j,j.predAbove i)
  refine Finset.sum_ninvolution g ?_ (by simp [g,Fin.succAbove_ne]) (by simp) ?_
  · rintro ⟨i,j⟩
    simp only [g,Fin.neg_one_pow_succAbove_add_predAbove,D.ff,neg_smul,add_neg_cancel]
  · rintro ⟨i,j⟩
    simp only [g,Fin.succAbove_succAbove_predAbove,Fin.predAbove_predAbove_succAbove]

def V : D.All →ₗ[R] D.All := LinearMap.pi fun q => (D.v q).comp (LinearMap.proj q)
def H : D.All →ₗ[R] D.All := LinearMap.pi fun
  | 0 => 0
  | q+1 => (D.alt q).comp (LinearMap.proj q)

theorem VH (x : D.All) : D.V (D.H x) = D.H (D.V x) := by
  funext q
  cases q with
  | zero => exact map_zero (D.v 0)
  | succ q =>
    change D.v _ (D.alt q (x q)) = D.alt q (D.v q (x q))
    simp only [alt_apply,map_sum,map_smul,D.vf]

theorem HH (x : D.All) : D.H (D.H x) = 0 := by
  funext q
  match q with
  | 0 => rfl
  | 1 => exact map_zero (D.alt 0)
  | q+2 => exact D.alt_sq q (x q)

def d (i : ℤ) : D.All →ₗ[R] D.All := D.V + i.negOnePow • D.H

theorem dd (i : ℤ) (x : D.All) : D.d (i+1) (D.d i x) = 0 := by
  have hv : D.V (D.V x) = 0 := funext fun q => D.vv q (x q)
  have hd (j : ℤ) (y : D.All) : D.d j y = D.V y + (j.negOnePow : ℤ) • D.H y := rfl
  simp only [hd,Int.negOnePow_succ,
    map_add,map_zsmul,D.HH,hv,D.VH,smul_zero,zero_add,add_zero,Units.val_neg,neg_smul,
    add_neg_cancel]

def part (i : ℤ) : Submodule R D.All where
  carrier := {x | ∀ q, x q ∈ D.E q (q-i)}
  zero_mem' q := (D.E q _).zero_mem
  add_mem' hx hy q := (D.E q _).add_mem (hx q) (hy q)
  smul_mem' a _ hx q := (D.E q _).smul_mem a (hx q)

theorem diff_mem {i : ℤ} {x : D.All} (hx : x ∈ D.part i) : D.d i x ∈ D.part (i+1) := by
  apply Submodule.add_mem (D.part (i+1))
  · intro q
    rw [show (q:ℤ)-(i+1) = q-i-1 by omega]
    exact D.vert (hx q)
  change (i.negOnePow : ℤ) • D.H x ∈ D.part (i+1)
  apply Submodule.smul_of_tower_mem (D.part (i+1)) (i.negOnePow : ℤ)
  intro q
  cases q with
  | zero => exact (D.E 0 _).zero_mem
  | succ q =>
    change D.alt q (x q) ∈ D.E _ _
    rw [alt_apply,show (↑(q+1):ℤ)-(i+1) = q-i by omega]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (D.horiz j (hx q))

def diff (i : ℤ) : ModuleCat.of R (D.part i) ⟶ ModuleCat.of R (D.part (i+1)) :=
  ModuleCat.ofHom ((D.d i).comp (D.part i).subtype |>.codRestrict _ fun x => D.diff_mem x.property)

def total : Koszul.Complex R :=
  CochainComplex.of (fun i => ModuleCat.of R (D.part i)) D.diff fun i =>
    ModuleCat.hom_ext (LinearMap.ext (fun x => Subtype.ext (D.dd i x.val)))

theorem total_d (i : ℤ) : D.total.d i (i+1) = D.diff i := CochainComplex.of_d _ _ _ _

end Double
end
end Commuting.V2
