import Commuting.Vanishing.Top
import Mathlib.RingTheory.Finiteness.Nakayama

/-! Derived Nakayama at a closed subscheme.  It is enough to work
with the annihilator of the highest nonvanishing cohomology module. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex Submodule
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (i : ℤ)

abbrev sc := K.sc' (i-1) i (i+1)
abbrev boundaries := LinearMap.range (sc K i).moduleCatToCycles

def homology :
    (K.homology i) ≃ₗ[R] ((Z K i) ⧸ boundaries K i) :=
  (K.homologyIsoSc' (i-1) i (i+1) (by simp) (by simp) ≪≫
    (sc K i).moduleCatHomologyIso).toLinearEquiv

def project : Z K i →ₗ[R] K.homology i :=
  (homology K i).symm.toLinearMap.comp (boundaries K i).mkQ

theorem project_surj : Function.Surjective (project K i) :=
  (homology K i).symm.surjective.comp (Submodule.mkQ_surjective _)

theorem project_eq_zero (x : Z K i) : project K i x = 0 ↔ x.val ∈ B K i := by
  change (homology K i).symm ((boundaries K i).mkQ x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b,hb⟩ => ⟨b,congrArg Subtype.val hb⟩,fun ⟨b,hb⟩ => ⟨b,Subtype.ext hb⟩⟩

abbrev ann := Module.annihilator R (K.homology i)

theorem mem_ann (r : R) : r ∈ ann K i ↔ ∀ x ∈ Z K i, r • x ∈ B K i := by
  rw [ann,Module.mem_annihilator]
  constructor
  · intro h x hx
    have ht := h (project K i ⟨x,hx⟩)
    rw [← map_smul,project_eq_zero] at ht
    exact ht
  · intro h y
    obtain ⟨x,rfl⟩ := project_surj K i y
    rw [← map_smul,project_eq_zero]
    exact h _ x.property

theorem one_mem_iff : 1 ∈ ann K i ↔ Limits.IsZero (K.homology i) := by
  rw [mem_ann,exact_iff]
  simp only [one_smul]
  exact Iff.rfl

variable (I : Ideal R)

theorem smul_top (h : Exhausted K i I) :
    (⊤ : Submodule R (K.homology i)) ≤ I • (⊤ : Submodule R (K.homology i)) := by
  intro u _
  obtain ⟨x,rfl⟩ := project_surj K i u
  obtain ⟨b,hb,v,hv,e⟩ := mem_sup.mp (h x.property)
  let z : Z K i := ⟨v,Submodule.smul_le_right hv⟩
  have hz : x-z ∈ LinearMap.ker (project K i) := by
    rw [LinearMap.mem_ker,project_eq_zero]
    change x.val - v ∈ B K i
    rwa [← e,add_sub_cancel_right]
  have he := sub_eq_zero.mp ((map_sub (project K i) x z).symm.trans hz)
  rw [he]
  have hm := Submodule.mem_map_of_mem (f := project K i)
    ((Submodule.mem_smul_top_iff I _ z).mpr hv)
  rwa [map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr (project_surj K i)] at hm

theorem annihilator [Module.Finite R (K.homology i)] (h : Exhausted K i I) :
    ∃ a ∈ ann K i, a - 1 ∈ I := by
  obtain ⟨a,ha,he⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I ⊤ Module.Finite.fg_top (smul_top K i I h)
  exact ⟨a,Module.mem_annihilator.mpr fun m => he m trivial,ha⟩

end
end Commuting.Vanishing
