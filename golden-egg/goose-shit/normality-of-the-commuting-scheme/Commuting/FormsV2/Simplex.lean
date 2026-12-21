import Commuting.Inner.Affine
import Commuting.Reductive.Form
import Commuting.Flags.Incidence
import Commuting.Roots.Fibre

/-! The Čech nerve of the frame cover of the double Borel bundle.
A simplex records several representatives of one flag, together with a
pair in its Borel. There is no commuting equation at this stage. -/
namespace Commuting.FormsV2
open Module LieAlgebra Flag Inner
noncomputable section
universe u
variable {k L : Type u} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra] {C : Chamber H}
    {m q : ℕ}

abbrev pair [IsAlgClosed k] [HasCentralRadical k L] (H : LieSubalgebra k L) [H.IsCartanSubalgebra] :=
  rootPairing_of_invariance (Reductive.diagonal H) (Reductive.dual k L) (Reductive.invariant k L)

@[ext] structure P (C : Chamber H) (q : ℕ) where
  g : Fin (q+1) → adjoint k L
  x : L
  y : L
  same : ∀ i j, (g i)⁻¹ * g j ∈ C.subgroup (Ad k L)
  hx : ∀ i, (Ad k L).act (g i)⁻¹ x ∈ C.b
  hy : ∀ i, (Ad k L).act (g i)⁻¹ y ∈ C.b

namespace P
def pull (f : Fin (m+1) → Fin (q+1)) (p : P C q) : P C m :=
  ⟨p.g ∘ f,p.x,p.y,fun i j => p.same (f i) (f j),fun i => p.hx (f i),fun i => p.hy (f i)⟩

def drop (i : Fin (q+2)) (p : P C (q+1)) : P C q := pull i.succAbove p

theorem drop_drop (i : Fin (q+3)) (j : Fin (q+2)) (p : P C (q+2)) :
    drop (j.predAbove i) (drop (i.succAbove j) p) = drop j (drop i p) :=
  P.ext (funext fun a => congrArg p.g (Fin.succAbove_succAbove_succAbove_predAbove i j a)) rfl rfl

variable (p : P C q) (i j l : Fin (q+1))
def bx : C.b := ⟨_,p.hx i⟩
def by' : C.b := ⟨_,p.hy i⟩
def borel : C.b →ₗ[k] C.b where
  toFun z := ⟨_,C.maps_b (Ad k L) (p.same i j) z.property⟩
  map_add' _ _ := Subtype.ext (equiv_add _ _ _)
  map_smul' _ _ := Subtype.ext (equiv_smul _ _ _)

def nil : C.pos →ₗ[k] C.pos where
  toFun z := ⟨_,C.maps_n (Ad k L) (p.same i j) z.property⟩
  map_add' _ _ := Subtype.ext (equiv_add _ _ _)
  map_smul' _ _ := Subtype.ext (equiv_smul _ _ _)

theorem borel_ofN (z : C.pos) : p.borel i j (C.ofN z) = C.ofN (p.nil i j z) := rfl

private theorem trans (z : L) :
    (Ad k L).act ((p.g i)⁻¹ * p.g j) ((Ad k L).act ((p.g j)⁻¹ * p.g l) z) =
      (Ad k L).act ((p.g i)⁻¹ * p.g l) z := by
  rw [← Adjoint.mul,mul_assoc,← mul_assoc (p.g j),mul_inv_cancel,one_mul]

@[simp] theorem borel_comp : (p.borel i j).comp (p.borel j l) = p.borel i l :=
  LinearMap.ext fun z => Subtype.ext (p.trans i j l z)

@[simp] theorem nil_comp : (p.nil i j).comp (p.nil j l) = p.nil i l :=
  LinearMap.ext fun z => Subtype.ext (p.trans i j l z)

private theorem self (z : L) : (Ad k L).act ((p.g i)⁻¹ * p.g i) z = z := by simp

@[simp] theorem borel_self : p.borel i i = LinearMap.id :=
  LinearMap.ext fun z => Subtype.ext (p.self i z)

@[simp] theorem nil_self : p.nil i i = LinearMap.id :=
  LinearMap.ext fun z => Subtype.ext (p.self i z)

private theorem move (z : L) :
    (Ad k L).act ((p.g i)⁻¹ * p.g j) ((Ad k L).act (p.g j)⁻¹ z) = (Ad k L).act (p.g i)⁻¹ z := by
  rw [Adjoint.mul,Adjoint.inv']

@[simp] theorem borel_bx : p.borel i j (p.bx j) = p.bx i := Subtype.ext (p.move i j p.x)
@[simp] theorem borel_by : p.borel i j (p.by' j) = p.by' i := Subtype.ext (p.move i j p.y)

def cartan (C : Chamber H) (g : adjoint k L) (a b : H) : P C 0 where
  g := fun _ => g
  x := (Ad k L).act g a
  y := (Ad k L).act g b
  same _ _ := by rw [inv_mul_cancel]; exact Subgroup.one_mem _
  hx _ := by rw [Adjoint.inv]; exact C.cartan_le a.property
  hy _ := by rw [Adjoint.inv]; exact C.cartan_le b.property

variable [IsAlgClosed k] [HasCentralRadical k L]
def bracket : C.pos := C.bracketN (Reductive.diagonal H) (p.bx i) (p.by' i)
def mx : H := C.project (pair H) (p.bx 0)
def my : H := C.project (pair H) (p.by' 0)

theorem borel_project (z : C.b) : C.project (pair H) (p.borel i j z) = C.project (pair H) z := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,C.ker,C.range_ofN]
  exact p.same i j z z.property

@[simp] theorem nil_bracket : p.nil i j (p.bracket j) = p.bracket i := by
  apply Subtype.ext
  change (Ad k L).act ((p.g i)⁻¹ * p.g j)
    ⁅(Ad k L).act (p.g j)⁻¹ p.x,(Ad k L).act (p.g j)⁻¹ p.y⁆ = _
  rw [LieEquiv.map_lie,p.move,p.move]
  rfl

@[simp] theorem borel_bracket :
    p.borel i j (C.ofN (p.bracket j)) = C.ofN (p.bracket i) := by
  rw [borel_ofN,nil_bracket]

theorem project_bx : C.project (pair H) (p.bx i) = p.mx := by
  rw [← p.borel_project 0 i,p.borel_bx]; rfl

theorem project_by : C.project (pair H) (p.by' i) = p.my := by
  rw [← p.borel_project 0 i,p.borel_by]; rfl

theorem mx_pull (f : Fin (m+1) → Fin (q+1)) : (pull f p).mx = p.mx := p.project_bx (f 0)
theorem my_pull (f : Fin (m+1) → Fin (q+1)) : (pull f p).my = p.my := p.project_by (f 0)

variable (C) (g : adjoint k L) (a b : H)
omit [IsAlgClosed k] [HasCentralRadical k L] in
@[simp] theorem cartan_bx : (cartan C g a b).bx 0 = C.ofT a := Subtype.ext ((Ad k L).inv g a)
omit [IsAlgClosed k] [HasCentralRadical k L] in
@[simp] theorem cartan_by : (cartan C g a b).by' 0 = C.ofT b := Subtype.ext ((Ad k L).inv g b)
@[simp] theorem cartan_mx : (cartan C g a b).mx = a := by rw [mx,cartan_bx,C.project_left]
@[simp] theorem cartan_my : (cartan C g a b).my = b := by rw [my,cartan_by,C.project_left]
@[simp] theorem bracket_cartan : (cartan C g a b).bracket 0 = 0 := by
  rw [bracket,cartan_bx,cartan_by]
  exact Subtype.ext (zero_on_cartan H (Reductive.diagonal H) a.property b.property)

end P
end
end Commuting.FormsV2
