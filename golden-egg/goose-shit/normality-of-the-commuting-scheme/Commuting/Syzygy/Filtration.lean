import Commuting.Syzygy.Resolution
import Commuting.Filtration

/-! Bounded coherent cohomology descends from Kn to Kb by the
Cartan filtration. No separate finiteness hypothesis is needed for
the complex with the Borel equations. -/
namespace Commuting.Syzygy
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {R : Type u} [CommRing R] {N : Koszul.Complex R}
    (H : Coherent N) (F : FlagFiltration N)

def coordinates (j : ℕ) (i : ℤ) :
    (F.Q j).homology i →ₗ[R] (Fin (F.count j) → N.homology (i+j)) :=
  LinearMap.pi fun s => (F.coord j i s).hom

theorem coordinates_injective (j : ℕ) (i : ℤ) : Function.Injective (coordinates F j i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let f : ModuleCat.of R R ⟶ (F.Q j).homology i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have h : f = 0 := by
    apply F.detect j i f
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change F.coord j i s (r • x) = 0
    rw [map_smul,show F.coord j i s x = 0 from congrFun hx s,smul_zero]
  have e : (1:R) • x = 0 := ConcreteCategory.congr_hom h 1
  rwa [one_smul] at e

variable [IsNoetherianRing R]

include H in
theorem finite_layer (j : ℕ) (i : ℤ) : IsNoetherian R ((F.Q j).homology i) := by
  letI := H.finite (i+j)
  exact isNoetherian_of_injective _ (coordinates_injective F j i)

include H in
theorem finite_filtration (i : ℤ) : Module.Finite R ((F.J 0).homology i) := by
  suffices aux : ∀ m j : ℕ, j+m = F.rank+1 → IsNoetherian R ((F.J j).homology i) by
    haveI := aux (F.rank+1) 0 (by omega)
    exact IsNoetherian.finite _ _
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [add_zero] at hj
    rw [hj]
    haveI := ModuleCat.subsingleton_of_isZero (F.ends i)
    infer_instance
  | succ m ih =>
    intro j hj
    haveI := ih (j+1) (by omega)
    haveI := finite_layer H F j i
    exact isNoetherian_of_range_eq_ker _ _
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ((F.exact j).homology_exact₂ i))

omit [IsNoetherianRing R] in
theorem vanishing_filtration (i : ℤ)
    (h : ∀ j : ℕ, j ≤ F.rank → Limits.IsZero (N.homology (i+j))) :
    Limits.IsZero ((F.J 0).homology i) := by
  suffices aux : ∀ m j : ℕ, j+m = F.rank+1 → Limits.IsZero ((F.J j).homology i)
    from aux (F.rank+1) 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    rw [hj]
    exact F.ends i
  | succ m ih =>
    intro j hj
    apply ((F.exact j).homology_exact₂ i).isZero_X₂
    · exact (ih (j+1) (by omega)).eq_of_src _ _
    apply F.detect j i
    exact fun _ => (h j (by omega)).eq_of_tgt _ _

def Coherent.borel : Coherent (F.J 0) where
  a := H.a - F.rank
  b := H.b
  below i hi := vanishing_filtration F i (fun _ hj => H.below _ (by omega))
  above i hi := vanishing_filtration F i (fun _ _ => H.above _ (by omega))
  finite := finite_filtration H F

end
end Commuting.Syzygy
