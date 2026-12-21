import Commuting.Transverse
import Commuting.Sheets

/-! The transpose on an individual sheet, followed by restriction to a
line in the Cartan.  The polynomial unit is an output of the argument. -/
namespace Commuting
open CategoryTheory Polynomial
noncomputable section
universe u v w

/-- Local geometric data. Q is passage from complexes to the local
derived category. H is degree-zero cohomology restricted to a line,
and a and b identify the two restrictions with functions on that line.
No isomorphism of the restriction map or of its transpose is assumed. -/
structure SheetLine (k : Type u) [Field k] where
  R : Type u
  [ring : CommRing R]
  [base : Algebra k R]
  L : Type u
  [lieRing : LieRing L]
  [lie : LieAlgebra R L]
  borel : LieSubalgebra R L
  x : borel
  ι : Type u
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  e : Module.Basis ι R (Flag.Normal borel)
  roots : ι → Rˣ
  eigen : ∀ i, Flag.normalAd borel x (e i) = (roots i : R) • e i
  K : Koszul.Complex (MvPolynomial ι R)
  flat : ∀ i, Module.Flat (MvPolynomial ι R) (K.X i)
  C : Type v
  [cat : Category.{w} C]
  D : Cᵒᵖ ⥤ C
  Q : Koszul.Complex (MvPolynomial ι R) ⥤ C
  localizes : ∀ {A B} (f : A ⟶ B), QuasiIso f → IsIso (Q.map f)
  X : Paired D
  Y : Paired D
  src : X.obj ≅ Q.obj (Koszul.tensor K (Flag.normalEquations borel x e))
  tgt : Y.obj ≅ Q.obj (Koszul.quotient K (Flag.normalEquations borel x e))
  H : C ⥤ ModuleCat.{u} k[X]
  a : H.obj X.obj ≅ ModuleCat.of k[X] k[X]
  b : H.obj Y.obj ≅ ModuleCat.of k[X] k[X]

namespace SheetLine
attribute [instance] ring base lieRing lie finite dec cat
variable {k : Type u} [Field k] (P : SheetLine.{u,v,w} k)

def restriction : P.X.obj ⟶ P.Y.obj :=
  P.src.hom ≫ P.Q.map (Koszul.project P.K (Flag.normalEquations P.borel P.x P.e)) ≫ P.tgt.inv

instance restrictionIso : IsIso P.restriction := by
  letI := P.flat
  haveI := P.localizes _ (Flag.sheet P.borel P.x P.e P.roots P.eigen P.K).2
  unfold restriction
  infer_instance

def transpose : k[X] →ₗ[k[X]] k[X] :=
  (P.b.inv ≫ P.H.map (P.X.transpose P.Y P.restriction) ≫ P.a.hom).hom

/-- The transpose is invertible by the Koszul calculation and duality. -/
def automorphism : k[X] ≃ₗ[k[X]] k[X] :=
  (P.b.symm ≪≫ P.H.mapIso (asIso (P.X.transpose P.Y P.restriction)) ≪≫ P.a).toLinearEquiv

theorem unit : IsUnit (P.transpose 1) ∧ ∀ f, P.transpose f = P.transpose 1 * f :=
  sheet_unit P.automorphism

theorem endpoints {f : k → k} (h : ∀ r : k, (P.transpose 1).eval r = f r) :
    Joined k (f 0) (f 1) :=
  ⟨P.automorphism,h 0,h 1⟩

end SheetLine

variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) {B : Type u} [CommRing B] [Algebra (Coord e) B]

/-- The two base-change conditions ask for agreement on the identity
sheet of a split flag chart. The other sheets are related by equivariance. -/
structure LocalSheets (W : Type*) [Group W] [DecidableEq W] (t : B →ₗ[Coord e] Coord e) where
  cartan : Submodule k L
  reg : cartan → Prop
  a₀ : cartan
  regular : reg a₀
  regular_smul : ∀ s : k, s ≠ 0 → reg (s • a₀)
  fiber : cartan → cartan → (W → k) →ₗ[k] k
  value : ∀ s : k, s ≠ 0 →
    point e (s • (a₀ : L)) 0 (lie_zero _) (t 1) = fiber (s • a₀) 0 1
  rows : ∀ a, reg a → ∀ b c, ∃ P : SheetLine.{u,v,w} k, ∀ r : k,
    (P.transpose 1).eval r = weights (fiber a (b + r • (c-b))) 1
  cols : ∀ b, reg b → ∀ a c, ∃ P : SheetLine.{u,v,w} k, ∀ r : k,
    (P.transpose 1).eval r = weights (fiber (a + r • (c-a)) b) 1
  move : W → cartan ≃ₗ[k] cartan
  regular_move : ∀ w a, reg a → reg (move w a)
  equivariance : ∀ w a b, reg a ∨ reg b → ∀ f : W → k,
    fiber (move w a) (move w b) (fun v => f (w*v)) = fiber a b f

namespace LocalSheets
variable {e} {W : Type*} [Group W] [DecidableEq W] {t : B →ₗ[Coord e] Coord e}
    (S : LocalSheets e W t)

def sheets : Sheets e W t where
  cartan := S.cartan
  reg := S.reg
  a₀ := S.a₀
  regular := S.regular
  regular_smul := S.regular_smul
  fiber := S.fiber
  value := S.value
  rows := by
    intro a ha b c
    obtain ⟨P,h⟩ := S.rows a ha b c
    exact ⟨P.automorphism,by simpa using h 0,by simpa [add_comm] using h 1⟩
  cols := by
    intro b hb a c
    obtain ⟨P,h⟩ := S.cols b hb a c
    exact ⟨P.automorphism,by simpa using h 0,by simpa [add_comm] using h 1⟩
  move := S.move
  regular_move := S.regular_move
  equivariance := S.equivariance

theorem lemmaThree [Fintype W] :
    ∃ c : kˣ, ∀ a b, S.reg a ∨ S.reg b → ∀ f : W → k,
      S.fiber a b f = (c:k) * Algebra.trace k (W → k) f := by
  rw [TracePairing.splitTrace_eq]
  exact S.sheets.lemmaThree
end LocalSheets
end
end Commuting
