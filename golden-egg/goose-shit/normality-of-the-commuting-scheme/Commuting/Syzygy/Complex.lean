import Commuting.Vanishing.Origin
import Commuting.Syzygy.Thread
import Commuting.Syzygy.Short
import Commuting.GlobalDual.Dual

/-! The resulting bounded complex of finite projectives and its
quasi-isomorphism to the given complex. -/
namespace Commuting.Syzygy.Sequence
open CategoryTheory HomologicalComplex Module Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R] {K : Koszul.Complex R} (E : Sequence K)

theorem dd (i : ℤ) (x : (E.s i).term) :
    (E.d (i+1)).d ((E.d i).d x) = 0 := by
  change _ ∈ LinearMap.ker (E.d (i+1)).d
  rw [(E.d (i+1)).kernel]
  have h := LinearMap.mem_range_self (E.d i).d x
  rw [(E.d i).range] at h
  exact h.1

def complex : Koszul.Complex R :=
  CochainComplex.of (fun i => (E.s i).term) (fun i => ModuleCat.ofHom (E.d i).d)
    (fun i => ModuleCat.hom_ext (LinearMap.ext (E.dd i)))

theorem differential (i : ℤ) : E.complex.d i (i+1) = ModuleCat.ofHom (E.d i).d :=
  CochainComplex.of_d _ _ _ _

def compare : E.complex ⟶ K where
  f i := ModuleCat.ofHom (E.s i).map
  comm' i j h := by
    change i+1 = j at h
    subst j
    rw [E.differential]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => ((E.d i).comm x).symm))

theorem cycles (i : ℤ) : Z E.complex i = (E.s i).ker := by
  unfold Z
  rw [E.differential]
  exact (E.d i).kernel

theorem image_succ (i : ℤ) (x : (E.s (i+1)).term) (hx : x ∈ (E.s (i+1)).rel) :
    ∃ y, E.complex.d i (i+1) y = x := by
  rw [E.differential]
  rw [← (E.d i).range] at hx
  exact hx

theorem image (i : ℤ) (x : (E.s i).term) (hx : x ∈ (E.s i).rel) : x ∈ B E.complex i := by
  have hv (i j : ℤ) (he : j+1=i) (y : (E.s i).term) (hy : y ∈ (E.s i).rel) :
      ∃ z, E.complex.d j i z = y := by
    subst i
    exact E.image_succ j y hy
  exact hv i (i-1) (by omega) x hx

instance quasiIso : QuasiIso E.compare := by
  apply quasi
  · intro i y hy
    rw [E.cycles]
    exact (E.s i).onto y hy
  intro i x hx h
  rw [E.cycles] at hx
  exact E.image i x ⟨hx,h⟩

theorem perfect : GlobalDual.Perfect E.complex :=
  ⟨fun i => (E.s i).finite,fun i => (E.s i).proj,E.lower⟩

theorem positive (h : Positive K) : Ginzburg.Parameter.Positive E.complex :=
  ⟨E.upper,fun n => (E.s n).proj,fun i hi => (h i hi).of_iso (isoOfQuasiIsoAt E.compare i)⟩

end
end Commuting.Syzygy.Sequence
