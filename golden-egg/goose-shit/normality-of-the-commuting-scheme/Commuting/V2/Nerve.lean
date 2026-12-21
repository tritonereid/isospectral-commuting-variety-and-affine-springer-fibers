import Commuting.V2.Total
import Commuting.LayerV2.W

/-! Polynomial functions on a semi-simplicial affine presentation.
The coefficient ring acts by pullback from the base. The transition
maps act on exterior generators, contravariantly. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2
noncomputable section
universe u
variable {k R M : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]

structure Nerve (k R : Type u) [Field k] [CommRing R] where
  P : ℕ → Type u
  poly : ∀ q, Subalgebra k (P q → k)
  drop : ∀ {q}, Fin (q+2) → P (q+1) → P q
  twice : ∀ {q} (i : Fin (q+3)) (j : Fin (q+2)) p,
    drop (j.predAbove i) (drop (i.succAbove j) p) = drop j (drop i p)
  base : ∀ q, R →+* (P q → k)
  regular : ∀ q a, base q a ∈ poly q
  stable : ∀ {q} (i : Fin (q+2)) p a, base q a (drop i p) = base (q+1) a p

variable (S : Nerve k R)

def Nerve.reg {q : ℕ} {V : Type u} [AddCommGroup V] [Module k V] (x : S.P q → V) :=
  ∀ ℓ : Dual k V, (fun p => ℓ (x p)) ∈ S.poly q

structure Bundle (M : Type u) [AddCommGroup M] [Module k M] where
  c : ∀ {q}, S.P q → Dual k M
  f : ∀ {q}, Fin (q+2) → S.P (q+1) → M →ₗ[k] M
  natural : ∀ {q} (i : Fin (q+2)) p v, c p (f i p v) = c (S.drop i p) v
  comp : ∀ {q} (i : Fin (q+3)) (j : Fin (q+2)) p,
    (f (i.succAbove j) p).comp (f (j.predAbove i) (S.drop (i.succAbove j) p)) =
      (f i p).comp (f j (S.drop i p))
  vertical : ∀ {q} (x : S.P q → ExteriorAlgebra k M), S.reg x →
    S.reg (fun p => contraction (c p) (x p))
  horizontal : ∀ {q} (i : Fin (q+2)) (x : S.P q → ExteriorAlgebra k M), S.reg x →
    S.reg (fun p => ExteriorAlgebra.map (f i p) (x (S.drop i p)))

namespace Nerve
variable (M)
def A (q : ℕ) : ModuleCat.{u} R :=
  letI := Module.compHom (S.P q → ExteriorAlgebra k M) (S.base q)
  ModuleCat.of R (S.P q → ExteriorAlgebra k M)

def E (q : ℕ) (n : ℤ) : Submodule R (S.A M q) where
  carrier := {x | S.reg (q := q) (V := ExteriorAlgebra k M) x ∧ ∀ p, x p ∈ W k M n}
  zero_mem' := ⟨fun ℓ => by
    change (fun _ : S.P q => ℓ 0) ∈ S.poly q
    rw [map_zero]
    exact (S.poly q).zero_mem,fun _ => zero_mem _⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun ℓ => ?_,fun p => add_mem (hx.2 p) (hy.2 p)⟩
    change (fun p => ℓ (x p + y p)) ∈ S.poly q
    simpa only [Pi.add_def,map_add] using (S.poly q).add_mem (hx.1 ℓ) (hy.1 ℓ)
  smul_mem' a x hx := by
    refine ⟨fun ℓ => ?_,fun p => (W k M n).smul_mem (S.base q a p) (hx.2 p)⟩
    change (fun p => ℓ (S.base q a p • x p)) ∈ S.poly q
    simpa only [map_smul,smul_eq_mul,Pi.mul_def] using (S.poly q).mul_mem (S.regular q a) (hx.1 ℓ)
end Nerve

namespace Bundle
variable {S} (B : Bundle S M)

def v (q : ℕ) : S.A M q →ₗ[R] S.A M q where
  toFun x p := contraction (B.c p) (x p)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := funext fun p => map_smul (contraction (B.c p)) (S.base q a p) (x p)

def face {q : ℕ} (i : Fin (q+2)) : S.A M q →ₗ[R] S.A M (q+1) where
  toFun x p := ExteriorAlgebra.map (B.f i p) (x (S.drop i p))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := by
    funext p
    change ExteriorAlgebra.map _ (S.base q a (S.drop i p) • x (S.drop i p)) =
      S.base (q+1) a p • _
    rw [map_smul,S.stable]

theorem commute {q : ℕ} (i : Fin (q+2)) (p : S.P (q+1)) (x : ExteriorAlgebra k M) :
    contraction (B.c p) (ExteriorAlgebra.map (B.f i p) x) =
      ExteriorAlgebra.map (B.f i p) (contraction (B.c (S.drop i p)) x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun n => ⋀[k]^n M) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | homogeneous x => exact Exterior.natural _ _ _ (B.natural i p) x.property

def double : Double R where
  A := S.A M
  E := S.E M
  v := B.v
  face := B.face
  vv _ x := funext fun _ => square _ _
  vf i x := funext fun p => B.commute i p _
  ff i j x := by
    funext p
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk,← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map,S.twice,B.comp]
  vert {q n} {x} h := ⟨B.vertical x h.1,fun p => W_lowers _ (by omega : n=n-1+1) (h.2 p)⟩
  horiz {q n} i {x} h :=
    ⟨B.horizontal i x h.1,fun p => (res (B.f i p) n ⟨_,h.2 (S.drop i p)⟩).property⟩

abbrev total : Koszul.Complex R := B.double.total

end Bundle
end
end Commuting.V2
