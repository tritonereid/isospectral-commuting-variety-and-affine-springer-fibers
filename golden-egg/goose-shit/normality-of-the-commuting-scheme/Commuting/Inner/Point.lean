import Commuting.Inner.Coefficients

/-! Recovery of a Lie automorphism from any character of the matrix
coefficient algebra. Inverse and Lie identities descend by bilinearity. -/
namespace Commuting.Inner
open Module LieAlgebra Flag
noncomputable section
variable {k L G ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G] [Fintype ι]
    (e : Basis ι k L) (A : Adjoint k L G) (j : functions A →ₐ[k] k)

def ev (g : G) : functions A →ₐ[k] k where
  toFun r := r.val g
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

theorem ev_coeff (g : G) (b : Bool) (x : L) (l : Dual k L) :
    ev A g (coeff A b x l) = l (A.act (signed b g) x) := rfl

theorem hom_ext {r s : functions A} (h : ∀ g, ev A g r = ev A g s) : r = s :=
  Subtype.ext (funext h)

theorem dual_ext {x y : L} (h : ∀ l : Dual k L, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub,h l,sub_self]

def value (b : Bool) (x : L) : L := ∑ i, j (coeff A b x (e.coord i)) • e i

theorem value_eval (b : Bool) (x : L) (l : Dual k L) :
    l (value e A j b x) = j (coeff A b x l) := by
  have h : (∑ i, l (e i) • coeff A b x (e.coord i)) = coeff A b x l := by
    apply hom_ext
    intro g
    simp only [map_sum,map_smul,smul_eq_mul,ev_coeff]
    rw [← dual_expansion e l (A.act (signed b g) x)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← h,value,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def matrix (b : Bool) : Module.End k L where
  toFun := value e A j b
  map_add' x y := by
    apply dual_ext (k := k)
    intro l
    rw [map_add,value_eval,value_eval,value_eval,← map_add]
    congr 1
    apply hom_ext
    intro g
    simp only [ev_coeff,equiv_add,map_add]
  map_smul' r x := by
    apply dual_ext (k := k)
    intro l
    rw [RingHom.id_apply,map_smul,value_eval,value_eval,← map_smul]
    congr 1
    apply hom_ext
    intro g
    simp only [ev_coeff,equiv_smul,map_smul]

theorem matrix_eval (b : Bool) (x : L) (l : Dual k L) :
    l (matrix e A j b x) = j (coeff A b x l) := value_eval e A j b x l

theorem contract (b : Bool) (x : L) (l : Dual k L) (f : G → Dual k L)
    (v : L → functions A) (hv : ∀ y g, (v y).val g = f g y)
    (hl : ∀ y, l y = j (v y)) (r : functions A)
    (hr : ∀ g, r.val g = f g (A.act (signed b g) x)) :
    l (matrix e A j b x) = j r := by
  have he : ∑ i, coeff A b x (e.coord i) * v (e i) = r := by
    apply hom_ext
    intro g
    have hv' (z : L) : ev A g (v z) = f g z := hv z g
    rw [show ev A g r = _ from hr g]
    simp only [map_sum,map_mul,ev_coeff,hv']
    exact dual_expansion e (f g) _
  rw [← he,map_sum,← dual_expansion e l]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,matrix_eval,hl]

theorem inverse (b : Bool) (x : L) :
    matrix e A j (!b) (matrix e A j b x) = x := by
  apply dual_ext (k := k)
  intro l
  let m := l.comp (matrix e A j (!b))
  let f := fun g => l.comp (A.act (signed (!b) g)).toLinearEquiv.toLinearMap
  have h := contract e A j b x m f (fun y => coeff A (!b) y l)
    (fun _ _ => rfl) (fun y => matrix_eval e A j (!b) y l)
    (algebraMap k _ (l x)) (by
      intro g
      change l x = l (A.act (signed (!b) g) (A.act (signed b g) x))
      rw [signed_inv,A.inv])
  exact h.trans (j.commutes _)

theorem lie (b : Bool) (x y : L) :
    matrix e A j b ⁅x,y⁆ = ⁅matrix e A j b x,matrix e A j b y⁆ := by
  apply dual_ext (k := k)
  intro l
  rw [matrix_eval]
  let m := l.comp (ad k L (matrix e A j b x))
  let f := fun g => l.comp (ad k L (A.act (signed b g) x))
  let v := fun z => coeff A b x (l.comp (-ad k L z))
  symm
  apply contract e A j b y m f v
  · intro z g
    change l (-⁅z,A.act (signed b g) x⁆) = l ⁅A.act (signed b g) x,z⁆
    rw [lie_skew]
  · intro z
    unfold v
    rw [← matrix_eval e]
    change l ⁅matrix e A j b x,z⁆ = l (-⁅z,matrix e A j b x⁆)
    rw [lie_skew]
  · intro g
    rw [coeff_apply,LieEquiv.map_lie]; rfl

def point : Aut k L where
  act := {
    __ := matrix e A j false
    invFun := matrix e A j true
    left_inv := inverse e A j false
    right_inv := inverse e A j true
    map_lie' := fun {x y} => lie e A j false x y }

theorem point_apply (b : Bool) (x : L) : (signed b (point e A j)).act x = matrix e A j b x := by
  cases b <;> rfl
end
end Commuting.Inner
