import Commuting.Syzygy.Regular
import Commuting.Vanishing.Support

/-! A term in a finite projective replacement, together with its
cycles and a map to the corresponding term of the input complex.
The input terms can be infinitely generated. -/
namespace Commuting.Syzygy
open CategoryTheory Function Module Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (i : ℤ)

structure Slot where
  term : ModuleCat.{u} R
  finite : Module.Finite R term
  proj : Module.Projective R term
  ker : Submodule R term
  map : term →ₗ[R] K.X i
  cycles : ∀ x ∈ ker, map x ∈ Z K i
  onto : ∀ y ∈ Z K i, ∃ x ∈ ker, map x - y ∈ B K i

attribute [instance] Slot.finite Slot.proj
variable {K i}

abbrev Slot.rel (S : Slot K i) := S.ker ⊓ (B K i).comap S.map

structure Link (U : Slot K i) (S : Slot K (i+1)) where
  d : U.term →ₗ[R] S.term
  kernel : LinearMap.ker d = U.ker
  range : LinearMap.range d = S.rel
  comm : ∀ x, S.map (d x) = K.d i (i+1) (U.map x)

theorem Slot.all_rel (S : Slot K i) (hv : Limits.IsZero (K.homology i)) : S.rel = S.ker := by
  apply inf_eq_left.mpr
  intro x hx
  exact (exact_iff K i).mp hv (S.cycles x hx)

theorem Link.through {U : Slot K i} {S : Slot K (i+1)}
    (D : Link U S) (hv : Limits.IsZero (K.homology (i+1)))
    {n : ℕ} (h : Through R S.ker n) : Through R U.ker (n+1) := by
  have hr : LinearMap.range D.d = S.ker := D.range.trans (S.all_rel hv)
  let π := D.d.codRestrict S.ker (fun x => hr ▸ LinearMap.mem_range_self _ x)
  have hs : Surjective π := by
    intro x
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range D.d from hr.symm ▸ x.property)
    exact ⟨y,Subtype.ext hy⟩
  have he : Exact U.ker.subtype π := by
    intro x
    change _ ↔ x ∈ LinearMap.range U.ker.subtype
    rw [Submodule.range_subtype]
    rw [← D.kernel]
    exact ⟨fun h' => congrArg Subtype.val h',fun h' => Subtype.ext h'⟩
  exact step h U.ker.injective_subtype he hs

theorem Slot.lift {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (S : Slot K (i+1)) (f : P →ₗ[R] S.term) (hf : LinearMap.range f ≤ S.rel) :
    ∃ t : P →ₗ[R] K.X i, ∀ x, S.map (f x) = K.d i (i+1) (t x) := by
  have e : B K (i+1) = LinearMap.range (K.d i (i+1)).hom := by
    have h (j : ℤ) (hj : j = i) :
        LinearMap.range (K.d j (i+1)).hom = LinearMap.range (K.d i (i+1)).hom := by
      subst j; rfl
    exact h (i+1-1) (by omega)
  have he (x : P) : S.map (f x) ∈ LinearMap.range (K.d i (i+1)).hom := by
    rw [← e]
    exact (hf (LinearMap.mem_range_self _ x)).2
  let π := (K.d i (i+1)).hom
  obtain ⟨t,ht⟩ := projective_lifting_property π.rangeRestrict
    ((S.map.comp f).codRestrict _ he) (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩)
  exact ⟨t,fun x => (congrArg Subtype.val (DFunLike.congr_fun ht x)).symm⟩

variable (K i)
theorem cycles_cover [Module.Finite R (K.homology i)] :
    ∃ n : ℕ, ∃ f : (Fin n → R) →ₗ[R] K.X i, (∀ x, f x ∈ Z K i) ∧
      ∀ y ∈ Z K i, ∃ x, f x - y ∈ B K i := by
  obtain ⟨n,π,hπ⟩ := Module.Finite.exists_fin' R (K.homology i)
  obtain ⟨s,hs⟩ := projective_lifting_property (project K i) π (project_surj K i)
  refine ⟨n,(Z K i).subtype.comp s,fun x => (s x).property,fun y hy => ?_⟩
  let z : Z K i := ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hπ (project K i z)
  refine ⟨x,(project_eq_zero K i (s x - z)).mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun hs x).trans hx

end
end Commuting.Syzygy
