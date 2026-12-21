import Commuting.Cup.Vertical

/-! Bilinear pairings of Čech diagrams of cochain complexes. We leave
all output indices explicit to avoid transport of dependent terms. -/
namespace Commuting.Cup
open FibreModel Diagram
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    (P Q U : Diagram R I)

theorem sign_add (R : Type u) [CommRing R] (a b : ℤ) :
    sign R (a+b) = sign R a * sign R b := by
  by_cases h : Even a <;> by_cases h' : Even b <;> simp [sign,Int.even_add,h,h']

@[simp] theorem sign_sq (R : Type u) [CommRing R] (a : ℤ) : sign R a * sign R a = 1 := by
  by_cases h : Even a <;> simp [sign,h]

@[simp] theorem sign_zero (R : Type u) [CommRing R] : sign R 0 = 1 := by simp [sign]

structure Spatial where
  app : ∀ a b c : ℤ, a+b=c → Pair (P.row a) (Q.row b) (U.row c)
  rule : ∀ a b c a' b' c' : ℤ, ∀ (e : a+b=c) (ha : a+1=a') (hb : b+1=b') (hc : c+1=c')
    s x y, (U.diff c c').leg s ((app a b c e).app s x y) =
      (app a' b c' (by omega)).app s ((P.diff a a').leg s x) y +
      sign R a • (app a b' c' (by omega)).app s x ((Q.diff b b').leg s y)

variable [Fintype I]

namespace Spatial
variable {P Q U} (m : Spatial P Q U)

def cell (i j k q r s : ℤ) (e : i+j=k) (g : q+r=s) :
    (P.column q).X i →ₗ[R] (Q.column r).X j →ₗ[R] (U.column s).X k :=
  if h : 0 ≤ q ∧ 0 ≤ r then
    let f := (m.app (i-q) (j-r) (k-s) (by omega)).cup q r s
    let l := (P.chart i q (i-q) h.1 (by omega)).toLinearMap
    let t := (Q.chart j r (j-r) h.2 (by omega)).toLinearMap
    let u := (U.chart k s (k-s) (by omega) (by omega)).symm.toLinearMap
    sign R ((i-q)*r) • ((f.compl₁₂ l t).compr₂ u)
  else 0

theorem chart_cell (i j k q r s a b c : ℤ) (e : i+j=k) (g : q+r=s)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : a+q=i) (hb : b+r=j) (hc : c+s=k)
    (x : (P.column q).X i) (y : (Q.column r).X j) :
    U.chart k s c hs hc (m.cell i j k q r s e g x y) =
      sign R (a*r) • (m.app a b c (by omega)).cup q r s
        (P.chart i q a hq ha x) (Q.chart j r b hr hb y) := by
  obtain rfl : i-q=a := by omega
  obtain rfl : j-r=b := by omega
  obtain rfl : k-s=c := by omega
  rw [cell,dif_pos ⟨hq,hr⟩]
  simp only [LinearMap.smul_apply,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe,map_smul,LinearEquiv.apply_symm_apply]

end Spatial
end
end Commuting.Cup
