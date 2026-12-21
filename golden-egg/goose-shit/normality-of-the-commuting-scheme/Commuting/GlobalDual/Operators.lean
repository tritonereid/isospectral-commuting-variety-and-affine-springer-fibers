import Commuting.GlobalDual.Transverse
import Commuting.GlobalDual.Transpose

/-! Multiplication operators on the zero-degree algebra. The set of
operator values and fibre scalars realized by a self-adjoint map is
closed under sums and products, even without a strict algebra action
on the projective complex. -/
namespace Commuting.GlobalDual
open CategoryTheory Module Ginzburg.Parameter
noncomputable section
universe u
section
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    {Y : Koszul.Complex A} (J : Y.homology 0 ≃ₗ[A] T)

def Multiplies (u : Y ⟶ Y) (f : T) : Prop :=
  ∀ z : Z Y 0, J (classMap Y (act u z)) = f * J (classMap Y z)

theorem congr_class {k : Type u} [CommRing k] {φ : A →+* k} {d : ℕ}
    (P : Y ⟶ dual Y d) {x y : Z Y 0} (he : classMap Y x = classMap Y y)
    {v : low Y d} (hv : Closed φ Y d v) :
    φ (bilinear P x.val v) = φ (bilinear P y.val v) := by
  letI : Algebra A k := φ.toAlgebra
  have h := congrArg (transpose (B := k) P v hv) he
  rw [transpose_class,transpose_class] at h
  exact h

end

variable {k L ι T V : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    [CommRing T] [Algebra (Ambient ι k) T]
    [AddCommGroup V] [Module k V] {ρ : Restriction e Y}
    {φ : Ambient ι k →+* k} {j : V →ₗ[k] L} {r d : ℕ}
    (P : Y ⟶ dual Y d) (J : Y.homology 0 ≃ₗ[Ambient ι k] T) (q : Evaluation ρ φ j r)

def Operator (t : T) (c : k) : Prop :=
  ∃ u : Y ⟶ Y, Multiplies J u t ∧ Balanced u φ P ∧ q.Eigen u c

namespace Operator
variable {P J q} {x y : T} {a b : k}

theorem add (h : Operator P J q x a) (h' : Operator P J q y b) :
    Operator P J q (x+y) (a+b) := by
  obtain ⟨u,hx,hu,he⟩ := h
  obtain ⟨v,hy,hv,hf⟩ := h'
  refine ⟨u+v,?_,?_,?_⟩
  · intro z
    have hz : act (u+v) z = act u z + act v z := Subtype.ext rfl
    rw [hz,map_add,map_add,hx,hy,add_mul]
  · intro z w hw
    change φ (bilinear P ((act u z).val + (act v z).val) w) =
      φ (bilinear P z.val (negAction u d w + negAction v d w))
    rw [map_add,LinearMap.add_apply,map_add,map_add,map_add,hu _ _ hw,hv _ _ hw]
  · intro w hw
    change q.out (negAction u r w + negAction v r w) = _
    rw [map_add,he _ hw,hf _ hw,add_smul]

theorem mul (h : Operator P J q x a) (h' : Operator P J q y b) :
    Operator P J q (x*y) (a*b) := by
  obtain ⟨u,hx,hu,he⟩ := h
  obtain ⟨v,hy,hv,hf⟩ := h'
  -- On the tested classes only commutation on H⁰ is needed.
  refine ⟨v ≫ u,?_,?_,?_⟩
  · intro z
    change J (classMap Y (act u (act v z))) = _
    rw [hx,hy,mul_assoc]
  · intro z w hw
    change φ (bilinear P (act u (act v z)).val w) =
      φ (bilinear P z.val (negAction u d (negAction v d w)))
    have hc : classMap Y (act u (act v z)) = classMap Y (act v (act u z)) := by
      apply J.injective
      rw [hx,hy,hy,hx,mul_left_comm]
    rw [congr_class P hc hw,hv _ _ hw,hu _ _ (closed_action v hw)]
  · intro w hw
    change q.out (negAction u r (negAction v r w)) = _
    rw [he _ (closed_action v hw),hf _ hw,mul_smul]

theorem scalar (P : Y ⟶ dual Y d) (J : Y.homology 0 ≃ₗ[Ambient ι k] T)
    (q : Evaluation ρ φ j r) (x : Ambient ι k) :
    Operator P J q (algebraMap _ T x) (φ x) := by
  refine ⟨x • 𝟙 Y,?_,?_,?_⟩
  · intro z
    have hz : act (x • 𝟙 Y) z = x • z := Subtype.ext rfl
    rw [hz,map_smul,map_smul,Algebra.smul_def]
  · intro z w _
    change φ (bilinear P (x • z.val) w) = φ (bilinear P z.val (x • w))
    apply congrArg φ
    rw [map_smul,LinearMap.smul_apply,map_smul]
  · intro w _
    change q.out (x • w) = φ x • q.out w
    exact q.out.map_smulₛₗ _ _

end Operator
end
end Commuting.GlobalDual
