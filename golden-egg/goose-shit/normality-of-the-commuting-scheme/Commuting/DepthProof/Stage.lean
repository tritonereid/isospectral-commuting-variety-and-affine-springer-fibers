import Commuting.DepthProof.Equations
import Commuting.Vanishing.Column

/-! Coordinate matrices along a sequence of restrictions. An
intermediate equation need not be surjective. The ambient ring R
acts through the chart's polynomial algebra. -/
namespace Commuting.Excess
open Module Exterior Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R]

structure Base (R : Type u) [CommRing R] where
  A : Type u
  I : Type u
  [ring : CommRing A]
  [index : Fintype I]
  action : R →+* Pol A I

attribute [instance] Base.ring Base.index

structure Generators (U : Base R) where
  M : Type u
  [group : AddCommGroup M]
  [module : Module U.A M]
  forms : U.I → Dual U.A M

attribute [instance] Generators.group Generators.module

structure Sites (R : Type u) [CommRing R] where
  face : Type u
  base : face → Base R

abbrev Stage (F : Sites R) := ∀ c : F.face, Generators (F.base c)

variable {F : Sites R} (S : Stage F)
namespace Stage

abbrev Raw (p : ℕ) := ∀ c : F.face, V (F.base c).A (F.base c).I (S c).M p

def diff (p : ℕ) : S.Raw (p+1) →+ S.Raw p where
  toFun x c := boundary (S c).forms p (x c)
  map_add' x y := funext fun c => map_add _ (x c) (y c)
  map_zero' := funext fun _ => map_zero _

def mul (p : ℕ) (r : R) : S.Raw p →+ S.Raw p where
  toFun x c := times p ((F.base c).action r) (x c)
  map_add' x y := funext fun c => map_add _ (x c) (y c)
  map_zero' := funext fun _ => map_zero _

/-- A coordinate presentation includes the ring action, in order
to determine the differential in the next cone. -/
structure Model (K : Koszul.Complex R) (q : ℤ) where
  outside : ∀ i : ℤ, q < i → Subsingleton (K.X i)
  coord : ∀ (i : ℤ) (p : ℕ), q-i=p → K.X i ≃+ S.Raw p
  matrix : ∀ (i : ℤ) (p : ℕ) (hp : q-(i+1)=p) x,
    coord (i+1) p hp (K.d i (i+1) x) = S.diff p (coord i (p+1) (by omega) x)
  action : ∀ (i : ℤ) (p : ℕ) (hp : q-i=p) (r : R) x,
    coord i p hp (r • x) = S.mul p r (coord i p hp x)

/-- The last stage has split equations and therefore explicit
representatives in every homology group. -/
structure Full where
  family : ∀ c, Family (F.base c).A (F.base c).I (S c).M
  exact : ∀ c, (family c).coord = (S c).forms

def Full.atlas (h : S.Full) : Vanishing.Atlas where
  face := F.face
  chart c := {
    A := (F.base c).A
    I := (F.base c).I
    M := (S c).M
    family := h.family c }

variable {S} {K : Koszul.Complex R} {q : ℤ}

def Model.column (P : S.Model K q) (h : S.Full) : Vanishing.Column K q (h.atlas S) where
  outside := P.outside
  coord := P.coord
  matrix := by
    rintro i j p rfl hp x
    refine (P.matrix i p hp x).trans ?_
    funext c
    change boundary (S c).forms p _ = boundary (h.family c).coord p _
    rw [h.exact]
    rfl

end Stage
end
end Commuting.Excess
