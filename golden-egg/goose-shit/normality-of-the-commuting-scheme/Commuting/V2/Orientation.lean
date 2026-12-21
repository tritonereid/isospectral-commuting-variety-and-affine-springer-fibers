import Commuting.LayerV2.W
import Commuting.ShiftV2.Normalize
import Commuting.Leibniz

/-! The local internal Hom with values in a line.  A functional in
exterior degree p is supported on the complementary degree m−p. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2 ExteriorAlgebra
noncomputable section
universe u
variable {k R M Z : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]
  [AddCommGroup Z] [Module k Z] {m : ℕ}
set_option maxHeartbeats 650000

abbrev FormHom (k M Z : Type u) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] := ExteriorAlgebra k M →ₗ[k] Z

def supportedOn (m : ℕ) (p : ℤ) (f : FormHom k M Z) : Prop :=
  ∀ n : ℕ, p+n ≠ m → ∀ y : ⋀[k]^n M, f y.val = 0

structure Orientation (k M Z : Type u) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] (m : ℕ) where
  basis : Basis (Fin m) k M
  line : ↥(⋀[k]^m M) ≃ₗ[k] Z

namespace Orientation
variable (O : Orientation k M Z m)
abbrev vol := ShiftV2.normalized O.basis
def scalar := O.vol.topLine.symm.trans O.line

def pair : ExteriorAlgebra k M ≃ₗ[k] FormHom k M Z :=
  LinearEquiv.ofBijective
    { toFun := fun x => O.scalar.toLinearMap.comp (O.vol.out.comp (LinearMap.mul k _ x))
      map_add' := by
        intro x y
        exact LinearMap.ext fun z => by
          change O.scalar (O.vol.out ((x+y)*z)) = O.scalar (O.vol.out (x*z)) + O.scalar (O.vol.out (y*z))
          rw [add_mul,map_add,map_add]
      map_smul' := by
        intro a x
        exact LinearMap.ext fun z => by
          change O.scalar (O.vol.out ((a • x)*z)) = a • O.scalar (O.vol.out (x*z))
          rw [smul_mul_assoc,map_smul,map_smul] }
    (by
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        refine O.vol.detects x fun y => O.scalar.injective ?_
        rw [map_zero]
        exact DFunLike.congr_fun hx y
      intro f
      obtain ⟨x,h⟩ := O.vol.represents (O.scalar.symm.toLinearMap.comp f)
      exact ⟨x,LinearMap.ext fun y => O.scalar.apply_eq_iff_eq_symm_apply.mpr (h y)⟩)

theorem pair_apply (x y : ExteriorAlgebra k M) :
    O.pair x y = O.scalar (O.vol.out (x*y)) := rfl

theorem supported (p : ℤ) (x : ExteriorAlgebra k M) :
    supportedOn m p (O.pair x) ↔ x ∈ W k M p := by
  constructor
  · intro h
    let z := if 0 ≤ p then (Splitting.piece k M p.toNat x).val else 0
    have hz : z ∈ W k M p := by
      unfold z W
      split
      · exact Subtype.property _
      · exact zero_mem _
    suffices x = z from this.symm ▸ hz
    apply sub_eq_zero.mp
    apply O.vol.detects
    intro y
    rw [sub_mul,map_sub,sub_eq_zero]
    induction y using DirectSum.Decomposition.inductionOn (fun n => ⋀[k]^n M) with
    | zero => simp
    | add a b ha hb => rw [mul_add,mul_add,map_add,map_add,ha,hb]
    | @homogeneous n y =>
      by_cases hn : p+n = m ∧ 0 ≤ p
      · dsimp only [z]
        rw [if_pos hn.2]
        exact (O.vol.project_left (show p.toNat+n=m by omega) x y).symm
      have h0 : O.vol.out (x*y.val) = 0 := by
        by_cases hnm : n ≤ m
        · apply O.scalar.injective
          rw [map_zero]
          exact h n (by omega) y
        obtain ⟨y,hm⟩ := y
        change O.vol.out (x*y) = 0
        rw [above_rank O.basis (by rw [Fintype.card_fin]; omega),Submodule.mem_bot] at hm
        rw [hm,mul_zero,map_zero]
      rw [h0]
      by_cases hp : 0 ≤ p
      · exact (O.vol.vanishes (i := p.toNat+n) (by omega)
          (SetLike.GradedMul.mul_mem (W_degree hz) y.property)).symm
      rw [W_zero (lt_of_not_ge hp) hz,zero_mul,map_zero]
  intro hx n hn y
  rw [pair_apply]
  by_cases hp : 0 ≤ p
  · rw [O.vol.vanishes (i := p.toNat+n) (by omega)
      (SetLike.GradedMul.mul_mem (W_degree hx) y.property),map_zero]
  rw [W_zero (lt_of_not_ge hp) hx,zero_mul,map_zero,map_zero]

theorem out_contract (d : Dual k M) (z : ExteriorAlgebra k M) :
    O.vol.out (contraction d z) = 0 := by
  induction z using DirectSum.Decomposition.inductionOn (fun n => ⋀[k]^n M) with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | @homogeneous n x =>
    cases n with
    | zero =>
      obtain ⟨x,hx⟩ := x
      change O.vol.out (contraction d x) = 0
      rw [exteriorPower,pow_zero,Submodule.mem_one] at hx
      obtain ⟨a,ha⟩ := hx
      rw [← ha,contraction,CliffordAlgebra.contractLeft_algebraMap,map_zero]
    | succ n =>
      by_cases hn : n = m
      · obtain ⟨x,hx⟩ := x
        change O.vol.out (contraction d x) = 0
        rw [above_rank O.basis (by rw [Fintype.card_fin]; omega),Submodule.mem_bot] at hx
        rw [hx,map_zero,map_zero]
      exact O.vol.vanishes hn (lowers d x.property)

theorem differential (d : Dual k M) {p : ℤ} {x : ExteriorAlgebra k M} (hx : x ∈ W k M p)
    (y : ExteriorAlgebra k M) :
    O.pair (contraction d x) y = -((-1:k)^p.toNat • O.pair x (contraction d y)) := by
  have h := O.out_contract d (x*y)
  rw [leibniz d (W_degree hx),map_add,map_smul,add_eq_zero_iff_eq_neg] at h
  rw [pair_apply,pair_apply,h,map_neg,map_smul]

theorem transport (a : M →ₗ[k] M) (t : Z →ₗ[k] Z)
    (ht : ∀ w : ⋀[k]^m M, O.line (restriction a m w) = t (O.line w))
    (x y : ExteriorAlgebra k M) :
    O.pair (ExteriorAlgebra.map a x) (ExteriorAlgebra.map a y) = t (O.pair x y) := by
  rw [pair_apply,pair_apply,← map_mul]
  generalize x*y = z
  induction z using DirectSum.Decomposition.inductionOn (fun n => ⋀[k]^n M) with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,map_add,map_add,hu,hv]
  | @homogeneous n w =>
    by_cases h : n = m
    · subst n
      change O.line (O.vol.topLine.symm (O.vol.topLine (restriction a m w))) =
        t (O.line (O.vol.topLine.symm (O.vol.topLine w)))
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,ht]
    rw [O.vol.vanishes h (map_degree a w.property),O.vol.vanishes h w.property,
      map_zero,map_zero]

end Orientation
end
end Commuting.V2
