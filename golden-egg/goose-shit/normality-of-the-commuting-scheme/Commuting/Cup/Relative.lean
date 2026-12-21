import Commuting.Cup.Leibniz
import Commuting.FibreModel.Cochains

/-! Ordered Čech multiplication for compatible bilinear maps on
all intersections. Coefficients need not be constant. -/
namespace Commuting.Cup
open FibreModel Finset
noncomputable section
universe u v w w' w''
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    (P : Nerve.{u,v,w} R I) (Q : Nerve.{u,v,w'} R I) (U : Nerve.{u,v,w''} R I)

structure Pair where
  app : ∀ s, P.M s →ₗ[R] Q.M s →ₗ[R] U.M s
  comm : ∀ s t (h : s ⊆ t) x y, U.res s t h (app s x y) =
    app t (P.res s t h x) (Q.res s t h y)

def face (s t : Finset I) : P.Sections →ₗ[R] P.M s :=
  if h : t ⊆ s then (P.res t s h).comp (LinearMap.proj t) else 0

theorem face_eq (x : P.Sections) {s t : Finset I} (h : t ⊆ s) :
    face P s t x = P.res t s h (x t) := by
  rw [face,dif_pos h]
  rfl

theorem face_self (x : P.Sections) (s : Finset I) : face P s s x = x s := by
  rw [face_eq _ _ (Subset.refl _),P.identity]

theorem face_zero (x : P.Sections) (s t : Finset I) (ht : x t = 0) :
    face P s t x = 0 := by
  by_cases h : t ⊆ s
  · rw [face_eq _ _ h,ht,map_zero]
  rw [face,dif_neg h]
  rfl

def onFace (x : P.Sections) (s : Finset I) (t : Finset I) := face P s t x

theorem face_comp (x : P.Sections) {r s t : Finset I} (h : r ⊆ s) (g : s ⊆ t) :
    P.res s t g (onFace P x s r) = onFace P x t r := by
  rw [onFace,onFace,face_eq _ _ h,face_eq _ _ (h.trans g),P.comp]

variable {P Q U}
namespace Pair
variable (m : Pair P Q U)

def value (x : P.Sections) (y : Q.Sections) (s : Finset I) :=
  product (m.app s) (onFace P x s) (onFace Q y s) s

def mul : P.Sections →ₗ[R] Q.Sections →ₗ[R] U.Sections where
  toFun x := {
    toFun := m.value x
    map_add' y z := by
      funext s
      simp only [value,product,atCut,onFace,map_add,Pi.add_apply,sum_add_distrib]
    map_smul' r y := by
      funext s
      simp only [value,product,atCut,onFace,map_smul,Pi.smul_apply,smul_sum,RingHom.id_apply] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    funext s
    change m.value (x+y) z s = m.value x z s + m.value y z s
    simp only [value,product,atCut,onFace,map_add,LinearMap.add_apply,sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    funext s
    change m.value (r • x) y s = r • m.value x y s
    simp only [value,product,atCut,onFace,map_smul,LinearMap.smul_apply,smul_sum]

theorem restriction (x : P.Sections) (y : Q.Sections) {s t : Finset I} (h : t ⊆ s) :
    onFace U (m.mul x y) s t = product (m.app s) (onFace P x s) (onFace Q y s) t := by
  rw [onFace,face_eq _ _ h]
  change U.res t s h (m.value x y t) = _
  unfold value product
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [atCut,atCut,m.comm,face_comp P x (show front t i ⊆ t from filter_subset _ _) h,
    face_comp Q y (show back t i ⊆ t from filter_subset _ _) h]

end Pair

variable [Fintype I]

theorem boundary_at (P : Nerve.{u,v,w} R I) (x : P.Sections) (s : Finset I) :
    P.boundary x s = ∑ i ∈ s, Nerve.sign R s i • P.res (s.erase i) s
      (erase_subset i s) (x (s.erase i)) := by
  rw [P.boundary_apply,sum_apply,← sum_subset (s₁ := s) (s₂ := univ) (subset_univ s)
    (fun i _ hi => P.part_notMem x hi)]
  exact sum_congr rfl (fun _ hi => P.part_mem x hi)

theorem face_diff (P : Nerve.{u,v,w} R I) (x : P.Sections) {s t : Finset I} (h : t ⊆ s) :
    onFace P (P.boundary x) s t = diff R (onFace P x s) t := by
  rw [onFace,face_eq _ _ h,boundary_at,map_sum,diff]
  apply sum_congr rfl
  intro i _
  rw [map_smul,P.comp,onFace,face_eq _ _ ((erase_subset _ _).trans h)]

end
end Commuting.Cup
