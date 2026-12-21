import Commuting.Action
import Commuting.OrbitPolynomial

namespace Commuting.OrbitData
noncomputable section
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)
    {W : Type*} [Group W] (S : Reparam P W)

def cartanRing : Subalgebra k (P.t → k) :=
  Algebra.adjoin k (Set.range (fun l : P.t →ₗ[k] k => (l : P.t → k)))

/-- The surjectivity part of ordinary, one-element Chevalley
restriction. There is no hypothesis about a pair of commuting elements. -/
def Chevalley : Prop :=
  ∀ h : P.cartanRing, (∀ (w : W) (x : P.t), h.val (S.linear w x) = h.val x) →
    ∃ p : MvPolynomial ι k, ∀ g : G, ∀ x : P.t,
      MvPolynomial.aeval (⇑(e.repr (P.ad g x))) p = h.val x

def cartanForm (l : P.t →ₗ[k] k) : P.cartanRing :=
  ⟨l,Algebra.subset_adjoin (Set.mem_range_self l)⟩

def leftForm : (P.t →ₗ[k] k) →ₗ[k] P.imageRing e where
  toFun l := ⟨fun p => l p.2.1,Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_range_self l)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightForm : (P.t →ₗ[k] k) →ₗ[k] P.imageRing e where
  toFun l := ⟨fun p => l p.2.2,Algebra.subset_adjoin (Or.inr (Set.mem_range_self l))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection_constant (s : k) :
    P.projection e (Ideal.Quotient.mk _ (MvPolynomial.C s)) = algebraMap k (P.imageRing e) s := by
  apply Subtype.ext
  funext p
  change pairEval e (P.first p) (P.second p) (MvPolynomial.C s) = s
  simp [pairEval]

theorem generated (U : Subring (P.imageRing e))
    (ha : ∀ a, P.projection e a ∈ U) (hx : ∀ l, P.leftForm e l ∈ U)
    (hy : ∀ l, P.rightForm e l ∈ U) : ∀ r, r ∈ U := by
  rintro ⟨r,hr⟩
  induction hr using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ((⟨z,rfl⟩|⟨l,rfl⟩)|⟨l,rfl⟩)
    · exact ha z
    · exact hx l
    · exact hy l
  | algebraMap s =>
    change algebraMap k (P.imageRing e) s ∈ U
    rw [← projection_constant]
    exact ha _
  | add x y _ _ ihx ihy => exact U.add_mem ihx ihy
  | mul x y _ _ ihx ihy => exact U.mul_mem ihx ihy

open MvPolynomial in
def substitute (c d : k) : MvPolynomial ι k →ₐ[k] Ambient ι k :=
  aeval (fun i => C c * X (.inl i) + C d * X (.inr i))

omit [Fintype ι] in
theorem substitute_eval (c d : k) (x y : L) (p : MvPolynomial ι k) :
    pairEval e x y (substitute c d p) = MvPolynomial.aeval (⇑(e.repr (c • x + d • y))) p := by
  have h : (pairEval e x y).comp (substitute c d) =
      MvPolynomial.aeval (⇑(e.repr (c • x + d • y))) := by
    ext i
    simp [pairEval,substitute]
  exact DFunLike.congr_fun h p

variable [Fintype W]
open Polynomial

def cartanPoly (l : P.t →ₗ[k] k) : Polynomial P.cartanRing :=
  ∏ w, (X - C (P.cartanForm (l.comp (S.linear w))))

def atCartan (a : P.t) : P.cartanRing →+* k :=
  (Pi.evalRingHom (fun _ => k) a).comp P.cartanRing.val.toRingHom

theorem cartanPoly_eval (l : P.t →ₗ[k] k) (a : P.t) :
    (P.cartanPoly S l).map (P.atCartan a) = ∏ w, (X - C (l (S.linear w a))) := by
  simp only [cartanPoly,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
  rfl

theorem cartanPoly_fixed (l : P.t →ₗ[k] k) (n : ℕ) (w : W) (a : P.t) :
    ((P.cartanPoly S l).coeff n).val (S.linear w a) = ((P.cartanPoly S l).coeff n).val a := by
  change P.atCartan _ _ = P.atCartan _ _
  rw [← coeff_map,← coeff_map,cartanPoly_eval,cartanPoly_eval]
  simp only [← S.product]
  exact congrArg (fun q : Polynomial k => q.coeff n)
    ((Group.mulLeft_bijective w).prod_comp (fun v => X - C (l (S.linear v a))))

def atParam (p : P.Param) : P.imageRing e →+* k :=
  (Pi.evalRingHom (fun _ => k) p).comp (P.imageRing e).val.toRingHom

theorem orbitPoly_eval (c d : k) (l : P.t →ₗ[k] k) (p : P.Param) :
    (orbitPoly (S.action e) (c • P.leftForm e l + d • P.rightForm e l)).map (P.atParam e p) =
      (P.cartanPoly S l).map (P.atCartan (c • p.2.1 + d • p.2.2)) := by
  rw [cartanPoly_eval,orbitPoly,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro w _
  rw [Polynomial.map_sub,map_X,map_C]
  change X - C (c • l (S.move w p).2.1 + d • l (S.move w p).2.2) = _
  rw [S.a,S.b,map_add (S.linear w),map_smul (S.linear w),map_smul (S.linear w),map_add l,map_smul l,map_smul l]

theorem descends (restriction : P.Chevalley e S) (l : P.t →ₗ[k] k) (c d : k) :
    orbitPoly (S.action e) (c • P.leftForm e l + d • P.rightForm e l) ∈
      Polynomial.lifts (P.projection e) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  obtain ⟨q,hq⟩ := restriction _ (P.cartanPoly_fixed S l n)
  refine ⟨Ideal.Quotient.mk _ (substitute c d q),Subtype.ext ?_⟩
  funext p
  change pairEval e (P.first p) (P.second p) (substitute c d q) =
    P.atParam e p ((orbitPoly _ _).coeff n)
  rw [← coeff_map,P.orbitPoly_eval,coeff_map,substitute_eval]
  have he : c • P.first p + d • P.second p =
      P.ad p.1 (↑(c • p.2.1 + d • p.2.2) : L) := by
    change c • P.first p + d • P.second p =
      (P.ad p.1).toLinearEquiv (c • (p.2.1 : L) + d • (p.2.2 : L))
    rw [map_add,map_smul,map_smul]
    rfl
  rw [he]
  exact hq p.1 _

def pencil (restriction : P.Chevalley e S) :
    Pencil (P.projection e) (S.action e) k (P.t →ₗ[k] k) where
  left := P.leftForm e
  right := P.rightForm e
  scalars s := ⟨_,P.projection_constant e s⟩
  fixed w a := Subtype.ext (S.fixed e w a)
  generates := P.generated e
  descends := P.descends e S restriction

end
end Commuting.OrbitData
