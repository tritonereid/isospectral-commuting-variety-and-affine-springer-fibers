import Commuting.Chevalley.Density
import Commuting.Irreducible
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.FiniteStability

/-! Coordinate algebra of the group times one copy of the Cartan.
The group need only be presented by an integral affine function
algebra whose k-points are exhausted by the given group elements. -/
namespace Commuting.Flag.Adjoint
open Module MvPolynomial
noncomputable section

variable {k L G ι κ : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    {A : Adjoint k L G}

structure Affine (A : Adjoint k L G) where
  O : Subalgebra k (G → k)
  [integral : IsDomain O]
  [fg : Algebra.FiniteType k O]
  full : ∀ j : O →ₐ[k] k, ∃ g : G, ∀ p, j p = p.val g
  regular : ∀ (x : L) (l : Dual k L), (fun g => l (A.act g x)) ∈ O

namespace Affine
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
attribute [instance] integral fg
variable (U : A.Affine)

def atGroup (g : G) : U.O →ₐ[k] k where
  toFun p := p.val g
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

def matrixCoeff (x : L) (l : Dual k L) : U.O := ⟨_,U.regular x l⟩

variable {H : LieSubalgebra k L}

def action [H.IsCartanSubalgebra] [FiniteDimensional k L] (D : Diagonal H) :
    (A.orbit D).RegularAction where
  functions := U.O
  regular a l := U.regular a l

abbrev ParamRing (κ : Type*) := MvPolynomial κ U.O

local instance param_tower (κ : Type*) : IsScalarTower k U.O (U.ParamRing κ) :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := U.O) (A := U.ParamRing κ) (fun _ => rfl)

instance param_finite [Finite κ] : Algebra.FiniteType k (U.ParamRing κ) :=
  U.fg.trans (inferInstance : Algebra.FiniteType U.O (MvPolynomial κ U.O))

variable [Fintype ι] [Fintype κ] (e : Basis ι k L) (t : Basis κ k H)

def atParam (g : G) (a : H) : U.ParamRing κ →ₐ[k] k where
  __ := eval₂Hom (U.atGroup g).toRingHom (t.equivFun a)
  commutes' c := by
    change eval₂Hom _ _ (algebraMap k (U.ParamRing κ) c) = _
    rw [IsScalarTower.algebraMap_apply k U.O (U.ParamRing κ)]
    exact (eval₂Hom_C _ _ _).trans ((U.atGroup g).commutes c)

theorem atParam_coeff (g : G) (a : H) (r : U.O) :
    U.atParam t g a (C r) = r.val g := eval₂Hom_C _ _ _

theorem atParam_X (g : G) (a : H) (i : κ) :
    U.atParam t g a (X i) = t.coord i a := by
  change eval₂ _ _ (X i) = _
  rw [eval₂_X]
  rfl

theorem param_ext [Infinite k] {x y : U.ParamRing κ}
    (h : ∀ (g : G) (a : H), U.atParam t g a x = U.atParam t g a y) : x = y := by
  have he (g : G) : map (U.atGroup g).toRingHom x = map (U.atGroup g).toRingHom y := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨a,rfl⟩ := t.equivFun.surjective z
    rw [eval_map,eval_map]
    exact h g a
  apply MvPolynomial.ext
  intro m
  apply Subtype.ext
  funext g
  have e := congrArg (coeff m) (he g)
  rw [coeff_map,coeff_map] at e
  exact e

theorem all_points (j : U.ParamRing κ →ₐ[k] k) :
    ∃ (g : G) (a : H), j = U.atParam t g a := by
  let u : U.O →ₐ[k] U.ParamRing κ := IsScalarTower.toAlgHom k U.O _
  obtain ⟨g,hg⟩ := U.full (j.comp u)
  obtain ⟨a,ha⟩ := t.equivFun.surjective (fun i => j (X i))
  refine ⟨g,a,AlgHom.ext fun p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C r => rw [atParam_coeff]; exact hg r
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,atParam_X]
    exact congrArg (_ * ·) (congrFun ha i).symm

def cartan (l : Dual k H) : U.ParamRing κ :=
  ∑ i, algebraMap k _ (l (t i)) * X i

def orbitForm (l : Dual k L) : U.ParamRing κ :=
  ∑ i, C (U.matrixCoeff (t i) l) * X i

def base : MvPolynomial ι k →ₐ[k] U.ParamRing κ := aeval fun i => U.orbitForm t (e.coord i)

theorem cartan_eval (g : G) (a : H) (l : Dual k H) :
    U.atParam t g a (U.cartan t l) = l a := by
  rw [cartan,map_sum]
  conv_rhs => rw [← t.sum_repr a,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,AlgHom.commutes,atParam_X,map_smul,smul_eq_mul,mul_comm]
    rfl

theorem orbitForm_eval (g : G) (a : H) (l : Dual k L) :
    U.atParam t g a (U.orbitForm t l) = l (A.act g a) := by
  let f := (l.comp (A.act g).toLinearEquiv.toLinearMap).comp H.toSubmodule.subtype
  change _ = f a
  rw [orbitForm,map_sum]
  conv_rhs => rw [← t.sum_repr a,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,atParam_coeff,atParam_X,map_smul,smul_eq_mul,mul_comm]
    rfl

omit [Fintype ι] in
theorem base_eval (g : G) (a : H) (p : MvPolynomial ι k) :
    U.atParam t g a (U.base e t p) = aeval (⇑(e.repr (A.act g a))) p := by
  have eq : (U.atParam t g a).comp (U.base e t) = aeval (⇑(e.repr (A.act g a))) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,base,aeval_X,aeval_X,orbitForm_eval]
    rfl
  exact DFunLike.congr_fun eq p

variable [H.IsCartanSubalgebra] [FiniteDimensional k L] [CharZero k]
    [LieModule.IsTriangularizable k H L]

theorem dominant (D : Diagonal H) (E : A.Integrates) : Function.Injective (U.base e t) := by
  intro p q he
  apply sub_eq_zero.mp
  apply A.dense_regular e H E _ D
  intro g a _
  rw [← U.base_eval e t,map_sub,he,sub_self,map_zero]

end Affine
end
end Commuting.Flag.Adjoint
