import Commuting.Isospectral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Commuting.OrbitData
noncomputable section
open Polynomial
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)

/-- An integral algebra of functions on G containing the matrix
coefficients of the adjoint action restricted to the Cartan. -/
structure RegularAction where
  functions : Subalgebra k (G → k)
  [integral : IsDomain functions]
  regular : ∀ (a : P.t) (l : L →ₗ[k] k), (fun g => l (P.ad g a)) ∈ functions

variable (U : P.RegularAction)

theorem in_functions (a b : P.t) (f : P.imageRing e) :
    (fun g => f.val (g,a,b)) ∈ U.functions := by
  obtain ⟨f,hf⟩ := f
  change (fun g => f (g,a,b)) ∈ U.functions
  induction hf using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ((⟨r,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩)
    · obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
      change (fun g => pairEval e (P.ad g a) (P.ad g b) r) ∈ U.functions
      induction r using MvPolynomial.induction_on with
      | C c => simp [pairEval]; exact U.functions.algebraMap_mem c
      | add r s hr hs => simpa only [map_add,Pi.add_def] using U.functions.add_mem hr hs
      | mul_X r i hr =>
        simp only [map_mul]
        cases i with
        | inl i =>
          simp only [pairEval,MvPolynomial.aeval_X,Sum.elim_inl]
          exact U.functions.mul_mem hr (U.regular a (e.coord i))
        | inr i =>
          simp only [pairEval,MvPolynomial.aeval_X,Sum.elim_inr]
          exact U.functions.mul_mem hr (U.regular b (e.coord i))
    · exact U.functions.algebraMap_mem (f a)
    · exact U.functions.algebraMap_mem (f b)
  | algebraMap r => exact U.functions.algebraMap_mem r
  | add r s _ _ hr hs => exact U.functions.add_mem hr hs
  | mul r s _ _ hr hs => exact U.functions.mul_mem hr hs

def path (g : G) (a b c d : P.t) (r : k) : P.Param :=
  (g,a+r • (c-a),b+r • (d-b))

theorem restrict_path (g : G) (a b c d : P.t) (f : P.imageRing e) :
    ∃ q : k[X], ∀ r, q.eval r = f.val (P.path g a b c d r) := by
  obtain ⟨f,hf⟩ := f
  change ∃ q : k[X], ∀ r, q.eval r = f (P.path g a b c d r)
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ((⟨z,rfl⟩|⟨l,rfl⟩)|⟨l,rfl⟩)
    · obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      let coord (i : ι) := ((e.coord i).comp (P.ad g).toLinearEquiv.toLinearMap).comp P.t.subtype
      let lin (x y : P.t) (i : ι) := C (coord i x) + X * C (coord i (y-x))
      let φ : Ambient ι k →ₐ[k] k[X] := MvPolynomial.aeval (Sum.elim (lin a c) (lin b d))
      refine ⟨φ z,fun r => ?_⟩
      have eq : (Polynomial.aeval r).comp φ =
          pairEval e (P.first (P.path g a b c d r)) (P.second (P.path g a b c d r)) := by
        ext i
        cases i with
        | inl i =>
          simp only [pairEval,MvPolynomial.aeval_X,Sum.elim_inl]
          change _ = coord i (a+r • (c-a))
          simp [φ,lin]
        | inr i =>
          simp only [pairEval,MvPolynomial.aeval_X,Sum.elim_inr]
          change _ = coord i (b+r • (d-b))
          simp [φ,lin]
      simpa using DFunLike.congr_fun eq z
    · exact ⟨C (l a) + X * C (l (c-a)),fun r => by simp [path]⟩
    · exact ⟨C (l b) + X * C (l (d-b)),fun r => by simp [path]⟩
  | algebraMap c => exact ⟨C c,fun _ => eval_C⟩
  | add _ _ _ _ hr hs =>
    obtain ⟨q,hq⟩ := hr
    obtain ⟨p,hp⟩ := hs
    exact ⟨q+p,fun r => by rw [eval_add,hq,hp]; rfl⟩
  | mul _ _ _ _ hr hs =>
    obtain ⟨q,hq⟩ := hr
    obtain ⟨p,hp⟩ := hs
    exact ⟨q*p,fun r => by rw [eval_mul,hq,hp]; rfl⟩

variable [Infinite k]

theorem fiber_cross (x y : P.imageRing e) (h : x*y=0) (g : G) (a b c d : P.t) :
    x.val (g,a,b) * y.val (g,c,d) = 0 := by
  obtain ⟨p,hp⟩ := P.restrict_path e g a b c d x
  obtain ⟨q,hq⟩ := P.restrict_path e g a b c d y
  have he : p*q = 0 := by
    apply Polynomial.funext
    intro r
    rw [eval_mul,hp,hq,eval_zero]
    exact congrArg (fun z : P.imageRing e => z.val (P.path g a b c d r)) h
  rcases mul_eq_zero.mp he with h0|h0
  · have hz : x.val (g,a,b) = 0 := by simpa [h0,path] using (hp 0).symm
    rw [hz,zero_mul]
  · have hz : y.val (g,c,d) = 0 := by simpa [h0,path,add_comm] using (hq 1).symm
    rw [hz,mul_zero]

include U in
/-- Irreducibility of the orbit image, derived from irreducibility
of G and polynomial interpolation on the two Cartan factors. -/
theorem image_domain [Nonempty G] : IsDomain (P.imageRing e) := by
  letI := U.integral
  haveI : NoZeroDivisors (P.imageRing e) := by
    constructor
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hx' : x.val ≠ 0 := fun eq => hx (Subtype.ext eq)
    obtain ⟨⟨g,a,b⟩,hne⟩ := Function.ne_iff.mp hx'
    apply Subtype.ext
    funext p
    let X : U.functions := ⟨_,P.in_functions e U a b x⟩
    let Y : U.functions := ⟨_,P.in_functions e U p.2.1 p.2.2 y⟩
    have hxy : X * Y = 0 := Subtype.ext (funext fun t => P.fiber_cross e x y h t a b _ _)
    have hy := (mul_eq_zero.mp hxy).resolve_left (fun he =>
      hne (congrArg (fun f : U.functions => f.val g) he))
    exact congrArg (fun f : U.functions => f.val p.1) hy
  exact NoZeroDivisors.to_isDomain _
end
end Commuting.OrbitData
