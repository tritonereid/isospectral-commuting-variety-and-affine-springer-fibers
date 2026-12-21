import Commuting.FormsV2.Polynomial
import Commuting.FourCoordinates
import Commuting.Inner.Theorem

/-! The marked coefficient action survives every change of frame.
Its value on a simultaneous Cartan pair is precisely the isospectral
parametrization. -/
namespace Commuting.FormsV2
open Module LieAlgebra Inner MvPolynomial
noncomputable section
universe u v
variable {k L ι : Type u} {κ : Type v} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (e : Basis ι k L) (C : Flag.Chamber H) (t : Basis κ k H) (q : ℕ)

def coords (p : P C q) : (ι ⊕ ι) ⊕ (κ ⊕ κ) → k :=
  Sum.elim (Sum.elim (⇑(e.repr p.x)) (⇑(e.repr p.y)))
    (Sum.elim (fun i => t.coord i p.mx) (fun i => t.coord i p.my))

def four : FourCoordinates ι κ k →+* (P C q → k) :=
  Pi.ringHom fun p => eval (coords e C t q p)

theorem four_regular (a : FourCoordinates ι κ k) : four e C t q a ∈ poly C q := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    have he : four e C t q (MvPolynomial.C r) = algebraMap k _ r := funext fun _ => eval_C _
    rw [he]
    exact (poly C q).algebraMap_mem _
  | add _ _ ha hb => rw [map_add]; exact (poly C q).add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul]
    refine (poly C q).mul_mem ha ?_
    rw [show four e C t q (X i) = (fun p => coords e C t q p i) from funext fun _ => eval_X _]
    rcases i with ((i|i)|i|i)
    · exact regular_x C q (e.coord i)
    · exact regular_y C q (e.coord i)
    · exact (regular_bx C q 0).linear (C.project (pair H)) (t.coord i)
    · exact (regular_by C q 0).linear (C.project (pair H)) (t.coord i)

theorem four_pull {m : ℕ} (f : Fin (m+1) → Fin (q+1)) (p : P C q) (a : FourCoordinates ι κ k) :
    four e C t m a (P.pull f p) = four e C t q a p := by
  change eval (coords e C t m _) a = eval (coords e C t q p) a
  rw [coords,coords,p.mx_pull,p.my_pull]
  rfl

theorem four_first (p : P C q) (a : Ambient ι k) :
    four e C t q (rename Sum.inl a) p = pairEval e p.x p.y a := by
  induction a using MvPolynomial.induction_on with
  | C r => rw [rename_C,pairEval,aeval_C,Algebra.algebraMap_self_apply]; exact eval_C _
  | add _ _ ha hb => rw [map_add,map_add,Pi.add_apply,ha,hb,map_add]
  | mul_X _ i ha =>
    rw [map_mul,map_mul,Pi.mul_apply,ha,map_mul,rename_X,pairEval,aeval_X]
    exact congrArg (_ * ·) (eval_X _)

theorem four_cartan [Fintype ι] (g : adjoint k L) (x y : H) (a : FourCoordinates ι κ k) :
    four e C t 0 a (P.cartan C g x y) = ((data H).fourMap e t.coord a).val (g,x,y) := by
  rw [OrbitData.four_eval]
  change eval (coords e C t 0 _) a = _
  rw [coords,P.cartan_mx,P.cartan_my]
  rfl

theorem pair_regular (a : Ambient ι k) :
    (fun p : P C q => pairEval e p.x p.y a) ∈ poly C q := by
  let t := finBasis k H
  simp_rw [← four_first e C t q]
  exact four_regular _ _ _ _ _

end
end Commuting.FormsV2
