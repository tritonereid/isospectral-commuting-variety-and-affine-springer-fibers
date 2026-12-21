import Commuting.LayerV2.Coord

/-! The change of splitting is triangular. Its leading term and the differential
are computed in the same coordinates, including the sign of the shift. -/
namespace Commuting.LayerV2
open Exterior ExteriorAlgebra GlobalDual Module
noncomputable section
universe u
variable {A M T N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup T] [Module A T] [AddCommGroup N] [Module A N] {r : ℕ}
    (D : Splitting A T N M) (b : Basis (Fin r) A T)

private theorem compare (F : ExteriorAlgebra A M →ₗ[A] ExteriorAlgebra A M)
    (G : ℕ → ExteriorAlgebra A N →ₗ[A] ExteriorAlgebra A N)
    (p : ℤ) (x : W A M p) (j : ℕ) (s : Fin j ↪o Fin r)
    (h : ∀ i t, let y := read D b i t x.val
                F (put D b i t y) - put D b i t (G i y) ∈ J D.a (j+1)) :
    read D b j s (F x.val) = G j (read D b j s x.val) := by
  rw [← expand D b p x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  let y := read D b i t x.val
  have he : read D b j s (F (put D b i t y)) = read D b j s (put D b i t (G i y)) := by
    rw [← sub_eq_zero,← map_sub]
    unfold read
    rw [LinearMap.comp_apply,LinearMap.comp_apply,D.scan_higher j (h i t),map_zero,map_zero]
  rw [he]
  by_cases hi : i = j
  · subst i
    by_cases ht : t = s
    · subst t; rw [read_put,read_put]
    rw [read_put_other D b j s t ht,read_put_other D b j s t ht,map_zero]
  rw [read_put_ne D b s t hi,read_put_ne D b s t hi,map_zero]

theorem coord_δ (d : Dual A M) (d' : Dual A N) (he : ∀ x, d x = d' (D.p x))
    (p q : ℤ) (h : p=q+1) (x : W A M p) (j : ℕ) (s : Fin j ↪o Fin r) :
    coord D b q (δ d p q h x) j s =
      (-1 : A)^j • δ d' (p-j) (q-j) (by omega) (coord D b p x j s) := by
  have hd (v : T) : d (D.a v) = 0 := by
    rw [he,show D.p (D.a v) = 0 from
      LinearMap.mem_ker.mp (D.exact ▸ LinearMap.mem_range_self D.a v),map_zero]
  have hs : d.comp D.s = d' := LinearMap.ext fun v => (he _).trans (by rw [D.section_p])
  apply Subtype.ext
  refine compare D b (contraction d) (fun i => (-1 : A)^i • contraction d') p x j s ?_
  intro i t
  dsimp only [LinearMap.smul_apply]
  rw [put_eq,map_smul,put_eq,leibniz d (map_degree D.a (wedgeBasis b i t).property),
    D.cycles d hd,zero_mul,zero_add,D.natural_section,hs,sub_self]
  exact zero_mem _

theorem coord_res (f : M →ₗ[A] M) (g : N →ₗ[A] N) (ha : ∀ t, f (D.a t) = D.a t)
    (hp : ∀ m, D.p (f m) = g (D.p m)) (p : ℤ) (x : W A M p) (j : ℕ)
    (hx : ∀ i, i<j → coord D b p x i = 0) (s : Fin j ↪o Fin r) :
    coord D b p (res f p x) j s = res g (p-j) (coord D b p x j s) := by
  have ht : (ExteriorAlgebra.map f).comp (ExteriorAlgebra.map D.a) = ExteriorAlgebra.map D.a := by
    ext m; simp [ha]
  have hn : (ExteriorAlgebra.map D.p).comp ((ExteriorAlgebra.map f).comp (ExteriorAlgebra.map D.s)) =
      (ExteriorAlgebra.map D.p).comp ((ExteriorAlgebra.map D.s).comp (ExteriorAlgebra.map g)) := by
    ext m; simp [hp,D.section_p _]
  apply Subtype.ext
  refine compare D b (ExteriorAlgebra.map f).toLinearMap (fun _ =>
    (ExteriorAlgebra.map g).toLinearMap) p x j s ?_
  intro i t
  dsimp only [AlgHom.toLinearMap_apply]
  by_cases hi : i < j
  · have hz : read D b i t x.val = 0 := congrArg Subtype.val (congrFun (hx i hi) t)
    rw [hz,map_zero,map_zero,map_zero,map_zero,sub_self]
    exact zero_mem _
  apply (antitone_nat_of_succ_le (J_descending D.a) (show j+1 ≤ i+1 by omega))
  rw [put_eq,put_eq,map_mul,← AlgHom.comp_apply,ht,← mul_sub]
  apply extra_factor
  · rw [← ι_range_map_map,← Submodule.map_pow]
    exact ⟨_,(wedgeBasis b i t).property,rfl⟩
  rw [← kernel_eq D.a D.p D.exact D.s D.section_p,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun hn _

/-- Vanishing of the lower coordinates is precisely the Cartan ideal filtration. -/
theorem coord_mem_iff (p : ℤ) (x : W A M p) (j : ℕ) :
    (∀ i, i < j → coord D b p x i = 0) ↔ x.val ∈ J D.a j := by
  have h := antitone_nat_of_succ_le (J_descending D.a)
  constructor
  · intro hx
    rw [← expand D b p x]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun t _ => ?_
    by_cases hi : i < j
    · rw [show read D b i t x.val = 0 from congrArg Subtype.val (congrFun (hx i hi) t),map_zero]
      exact zero_mem _
    exact h (le_of_not_gt hi) (lift_mem D.a i (wedgeBasis b i t) _)
  intro hx i hi
  funext t
  apply Subtype.ext
  change read D b i t x.val = 0
  rw [read,LinearMap.comp_apply,LinearMap.comp_apply,D.scan_higher i (h hi hx),map_zero,map_zero]

end
end Commuting.LayerV2
