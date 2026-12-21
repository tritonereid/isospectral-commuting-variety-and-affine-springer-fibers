import Commuting.Cup.Descend
import Commuting.Cup.Identity
import Commuting.FibreModel.Product

/-! A bilinear chain pairing induces a bilinear pairing of cohomology
modules, even though the terms need not be projective. -/
namespace Commuting.Cup
open FibreModel Diagram Vanishing
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {P Q U : Koszul.Complex R}

namespace Pairing
variable (m : Pairing P Q U) (i j k : ℤ) (e : i+j=k)

theorem cycle (x : Z P i) (y : Z Q j) : m.app i j k e x.val y.val ∈ Z U k := by
  change U.d k (k+1) _ = 0
  have hx : P.d i (i+1) x.val = 0 := x.property
  have hy : Q.d j (j+1) y.val = 0 := y.property
  rw [m.rule i j k _ (j+1) _ e rfl rfl rfl,hx,hy,map_zero,LinearMap.zero_apply,
    map_zero,smul_zero,add_zero]

def cycles : Z P i →ₗ[R] Z Q j →ₗ[R] Z U k where
  toFun x := ((m.app i j k e x.val).domRestrict (Z Q j)).codRestrict (Z U k) (m.cycle i j k e x)
  map_add' x y := LinearMap.ext fun z => Subtype.ext (by
    change m.app i j k e (x.val+y.val) z.val = m.app i j k e x.val z.val + m.app i j k e y.val z.val
    rw [map_add,LinearMap.add_apply])
  map_smul' a x := LinearMap.ext fun z => Subtype.ext (by
    change m.app i j k e (a • x.val) z.val = a • m.app i j k e x.val z.val
    rw [map_smul,LinearMap.smul_apply])

theorem left_boundary (x : Z P i) (hx : project P i x = 0) (y : Z Q j) :
    project U k (m.cycles i j k e x y) = 0 := by
  obtain ⟨a,ha⟩ := (project_eq_zero P i x).mp hx
  apply (project_eq_zero U k _).mpr
  have hy : Q.d j (j+1) y.val = 0 := y.property
  refine ⟨m.app (i-1) j (k-1) (by omega) a y.val,?_⟩
  change U.d (k-1) k _ = m.app i j k e x.val y.val
  rw [m.rule (i-1) j (k-1) i (j+1) k _ (by omega) rfl (by omega),hy,map_zero,
    smul_zero,add_zero]
  exact congrArg (fun w => m.app i j k e w y.val) ha

theorem right_boundary (y : Z Q j) (hy : project Q j y = 0) (x : Z P i) :
    project U k (m.cycles i j k e x y) = 0 := by
  obtain ⟨b,hb⟩ := (project_eq_zero Q j y).mp hy
  apply (project_eq_zero U k _).mpr
  have hx : P.d i (i+1) x.val = 0 := x.property
  refine ⟨sign R i • m.app i (j-1) (k-1) (by omega) x.val b,?_⟩
  change U.d (k-1) k _ = m.app i j k e x.val y.val
  rw [map_smul,m.rule i (j-1) (k-1) (i+1) j k _ rfl (by omega) (by omega),
    hx,map_zero,LinearMap.zero_apply,zero_add,smul_smul,sign_sq,one_smul]
  exact congrArg (m.app i j k e x.val) hb

def induced : P.homology i →ₗ[R] Q.homology j →ₗ[R] U.homology k :=
  descend₂ (project P i) (project_surj P i) (project Q j) (project_surj Q j)
    ((m.cycles i j k e).compr₂ (project U k)) (m.left_boundary i j k e) (m.right_boundary i j k e)

theorem induced_apply (x : Z P i) (y : Z Q j) :
    m.induced i j k e (project P i x) (project Q j y) =
      project U k (m.cycles i j k e x y) :=
  descend₂_apply _ _ _ _ _ _ _ x y

end Pairing

def UnitPair.product (m : UnitPair P) : Product R (P.homology 0) where
  mul := m.induced 0 0 0 rfl
  unit := project P 0 ⟨m.unit,m.closed⟩
  left := by
    intro x
    obtain ⟨y,rfl⟩ := project_surj P 0 x
    rw [m.induced_apply]
    exact congrArg (project P 0) (Subtype.ext (m.left 0 y.val))
  right := by
    intro x
    obtain ⟨y,rfl⟩ := project_surj P 0 x
    rw [m.induced_apply]
    exact congrArg (project P 0) (Subtype.ext (m.right 0 y.val))

def Unital.product {I : Type v} [LinearOrder I] [Fintype I] {D : Diagram R I}
    (m : Unital D) : Product R (D.total.homology 0) := m.total.product

end
end Commuting.Cup
