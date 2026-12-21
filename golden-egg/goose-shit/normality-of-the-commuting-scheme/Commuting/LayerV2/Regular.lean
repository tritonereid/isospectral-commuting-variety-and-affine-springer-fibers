import Commuting.LayerV2.Coord

/-! The bottom projection is restriction to the nilradical.
Split coordinates preserve regularity in both directions. -/
namespace Commuting.LayerV2
open Exterior ExteriorAlgebra GlobalDual Module
noncomputable section
universe u
variable {A M T N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup T] [Module A T] [AddCommGroup N] [Module A N] {r : ℕ}
    (D : Splitting A T N M) (b : Basis (Fin r) A T) (p : ℤ)

theorem coord_zero (x : W A M p) (s : Fin 0 ↪o Fin r) :
    (coord D b p x 0 s).val = (res D.p p x).val := by
  refine induction D b (fun z => read D b 0 s z = ExteriorAlgebra.map D.p z)
    (by simp) (fun _ _ hu hv => by dsimp only at *; rw [map_add,hu,hv,map_add]) ?_ (W_degree x.property)
  intro i q _ t w
  cases i with
  | zero =>
    have ht : t = s := RelEmbedding.ext fun a => Fin.elim0 a
    have he : (ExteriorAlgebra.map D.p).comp (ExteriorAlgebra.map D.s) = AlgHom.id A _ := by
      ext n; simp [D.section_p n]
    rw [ht,read_put,put_eq,wedgeBasis,Basis.mk_apply,blade,exteriorPower.ιMulti_apply_coe,
      ιMulti_zero_apply,map_one,one_mul,← AlgHom.comp_apply,he]
    rfl
  | succ i =>
    rw [read_put_ne D b s t (Nat.succ_ne_zero _)]
    symm
    change put D b (i+1) t w.val ∈ LinearMap.ker (ExteriorAlgebra.map D.p).toLinearMap
    rw [kernel_eq D.a D.p D.exact D.s D.section_p]
    apply antitone_nat_of_succ_le (J_descending D.a) (show 1 ≤ i+1 by omega)
    exact lift_mem D.a _ (wedgeBasis b (i+1) t) _

variable {P : Type u} (S : Subalgebra A (P → A))

theorem regular_coord (x : P → W A M p)
    (hx : ∀ ℓ : Dual A (ExteriorAlgebra A M), (fun a => ℓ (x a).val) ∈ S)
    (j : ℕ) (s : Fin j ↪o Fin r) (ℓ : Dual A (ExteriorAlgebra A N)) :
    (fun a => ℓ (coord D b p (x a) j s).val) ∈ S :=
  hx (ℓ.comp (read D b j s))

theorem regular_symm (x : P → ∀ j : ℕ, (Fin j ↪o Fin r) → W A N (p-j))
    (hx : ∀ j s, ∀ ℓ : Dual A (ExteriorAlgebra A N), (fun a => ℓ (x a j s).val) ∈ S)
    (ℓ : Dual A (ExteriorAlgebra A M)) :
    (fun a => ℓ ((coord D b p).symm (x a)).val) ∈ S := by
  have he : (fun a => ℓ ((coord D b p).symm (x a)).val) =
      ∑ j ∈ Finset.range (p.toNat+1), ∑ s, fun a => ℓ (put D b j s (x a j s).val) := by
    funext a
    change ℓ (∑ i ∈ Finset.range (p.toNat+1), ∑ s, put D b i s (x a i s).val) = _
    simp only [map_sum,Finset.sum_apply]
  rw [he]
  exact S.sum_mem fun i _ => S.sum_mem fun s _ => hx i s (ℓ.comp (put D b i s))

end
end Commuting.LayerV2
