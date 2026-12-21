import Commuting.Many
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.Operations

/-! Concrete cycles in a Koszul base change.  If the source complex
has zero cohomology above degree i, each degree i class of its cone
over multiplication by z comes from the source.  The argument uses
the mapping cone itself and works also when z is a zero divisor. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex CochainComplex Submodule
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R)

abbrev Z (i : ℤ) := LinearMap.ker (K.d i (i+1)).hom

abbrev B (i : ℤ) := LinearMap.range (K.d (i-1) i).hom

theorem exact_iff (i : ℤ) : Limits.IsZero (K.homology i) ↔ Z K i ≤ B K i := by
  rw [← exactAt_iff_isZero_homology,exactAt_iff' K (i-1) _ (i+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  rfl

namespace Cone
variable (z : R) (i : ℤ)
abbrev T := Koszul.step z K
abbrev right := ((mappingCone.inr (z • 𝟙 K)).f i).hom
abbrev left := ((mappingCone.inl (z • 𝟙 K)).v (i+1) i (by omega)).hom
abbrev first := ((mappingCone.fst (z • 𝟙 K)).val.v i (i+1) rfl).hom
abbrev second := ((mappingCone.snd (z • 𝟙 K)).v i i (add_zero _)).hom

theorem first_right (x : K.X i) : first K z i (right K z i x) = 0 :=
  ConcreteCategory.congr_hom (mappingCone.inr_f_fst_v (z • 𝟙 K) i _ rfl) x

theorem second_right (x : K.X i) : second K z i (right K z i x) = x :=
  ConcreteCategory.congr_hom (mappingCone.inr_f_snd_v (z • 𝟙 K) i) x

theorem decomposition (x : (T K z).X i) :
    left K z i (first K z i x) + right K z i (second K z i x) = x :=
  ConcreteCategory.congr_hom (mappingCone.id_X (z • 𝟙 K) i _ rfl) x

theorem first_d (x : (T K z).X (i-1)) :
    first K z i ((T K z).d (i-1) i x) =
      -K.d i (i+1) (((mappingCone.fst (z • 𝟙 K)).val.v (i-1) i (by omega)) x) := by
  have h := ConcreteCategory.congr_hom (mappingCone.d_fst_v' (z • 𝟙 K) i _ rfl) x
  exact h

theorem second_d (x : (T K z).X (i-1)) :
    second K z i ((T K z).d (i-1) i x) =
      z • ((mappingCone.fst (z • 𝟙 K)).val.v (i-1) i (by omega)) x +
        K.d (i-1) i (second K z (i-1) x) :=
  ConcreteCategory.congr_hom (mappingCone.d_snd_v (z • 𝟙 K) (i-1) i (by omega)) x

theorem first_cycle {x : (T K z).X i} (h : x ∈ Z (T K z) i) :
    first K z i x ∈ Z K (i+1) := by
  have he := ConcreteCategory.congr_hom
    (mappingCone.d_fst_v (z • 𝟙 K) i (i+1) _ rfl rfl) x
  change (T K z).d i (i+1) x = 0 at h
  change first K z (i+1) ((T K z).d i (i+1) x) = -K.d _ _ (first K z i x) at he
  rw [h,map_zero] at he
  exact neg_eq_zero.mp he.symm

theorem d_right (x : K.X i) :
    (T K z).d i (i+1) (right K z i x) = right K z (i+1) (K.d i (i+1) x) :=
  ConcreteCategory.congr_hom (mappingCone.inr_f_d (z • 𝟙 K) i _) x

theorem first_boundary (y : K.X i) :
    ∃ b ∈ B (T K z) i, first K z i b = K.d i (i+1) y := by
  let u := (mappingCone.inl (z • 𝟙 K)).v i (i-1) (by omega) (-y)
  refine ⟨_,⟨u,rfl⟩,?_⟩
  change first K z i ((T K z).d (i-1) i u) = _
  rw [first_d]
  have he : ((mappingCone.fst (z • 𝟙 K)).val.v (i-1) i (by omega)) u = -y :=
    ConcreteCategory.congr_hom (mappingCone.inl_v_fst_v (z • 𝟙 K) i (i-1) (by omega)) (-y)
  rw [he,map_neg,neg_neg]

theorem cycles_le (h : Limits.IsZero (K.homology (i+1))) :
    Z (T K z) i ≤ B (T K z) i ⊔ (Z K i).map (right K z i) := by
  intro x hx
  rw [← exactAt_iff_isZero_homology,exactAt_iff' K i _ (i+1+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨y,hy⟩ := h _ (first_cycle K z i hx)
  change K.d i (i+1) y = first K z i x at hy
  obtain ⟨b,hb,hb'⟩ := first_boundary K z i y
  have hf : first K z i (x-b) = 0 := by rw [map_sub,hb',← hy]; exact sub_self _
  have hr := decomposition K z i (x-b)
  rw [hf,map_zero,zero_add] at hr
  refine Submodule.mem_sup.mpr ⟨_,hb,_,⟨_,?_,hr⟩,add_sub_cancel _ _⟩
  have hc : b ∈ Z (T K z) i := by
    obtain ⟨u,rfl⟩ := hb
    exact ConcreteCategory.congr_hom ((T K z).d_comp_d _ _ _) u
  have hm : (T K z).d i (i+1) (x-b) = 0 := (Z (T K z) i).sub_mem hx hc
  rw [← hr,d_right] at hm
  exact (second_right K z (i+1) _).symm.trans (by rw [hm,map_zero])

end Cone
end
end Commuting.Vanishing
