import Commuting.Vanishing.Cover
import Commuting.DepthProof.Graded
import Commuting.Leibniz

/-! On each intersection in a finite cover, the vertical equations
are linear in the polynomial fibre. Compute their cohomology on the
whole Čech term from the split surjections on its separate charts. -/
namespace Commuting.Vanishing
open CategoryTheory Module
noncomputable section
universe u

structure Cell where
  A : Type u
  I : Type u
  M : Type u
  [ring : CommRing A]
  [index : Fintype I]
  [group : AddCommGroup M]
  [module : Module A M]
  family : Commuting.Excess.Family A I M

attribute [instance] Cell.ring Cell.index Cell.group Cell.module

namespace Cell
variable (U : Cell.{u})

abbrev raw (p : ℕ) := Commuting.Excess.V U.A U.I U.M p
abbrev tang (p : ℕ) := ↥(⋀[U.A]^p U.family.tangent)

/-- A trivialization on the affine intersection only. -/
def Rank (d : ℕ) := Nonempty (Basis (Fin d) U.A U.family.tangent)

theorem above_rank {d p : ℕ} (b : U.Rank d) (h : d < p) : Subsingleton (U.tang p) := by
  obtain ⟨b⟩ := b
  have e : (⋀[U.A]^p U.family.tangent) = ⊥ :=
    Exterior.above_rank b (by simpa)
  unfold tang
  rw [e]
  infer_instance

end Cell

structure Atlas where
  face : Type u
  chart : face → Cell.{u}

namespace Atlas
variable (A : Atlas.{u})

abbrev Raw (p : ℕ) := ∀ c, (A.chart c).raw p
abbrev Tang (p : ℕ) := ∀ c, (A.chart c).tang p
def Rank (d : ℕ) := ∀ c, (A.chart c).Rank d

theorem above_rank {d p : ℕ} (b : A.Rank d) (h : d < p) : Subsingleton (A.Tang p) := by
  letI : ∀ c, Subsingleton ((A.chart c).tang p) := fun c => (A.chart c).above_rank (b c) h
  infer_instance

def includeAt (p : ℕ) : A.Tang p →+ A.Raw p where
  toFun x c := (A.chart c).family.inclusion p (x c)
  map_add' x y := funext fun c => map_add _ (x c) (y c)
  map_zero' := funext fun _ => map_zero _

def delta (p : ℕ) : A.Raw (p+1) →+ A.Raw p where
  toFun x c := (A.chart c).family.delta p (x c)
  map_add' x y := funext fun c => map_add _ (x c) (y c)
  map_zero' := funext fun _ => map_zero _

def Closed : ∀ p : ℕ, A.Raw p → Prop
  | 0, _ => True
  | p+1, x => A.delta p x = 0

theorem closed (p : ℕ) (a : A.Tang p) : A.Closed p (A.includeAt p a) := by
  cases p with
  | zero => trivial
  | succ p => exact funext fun c => (A.chart c).family.delta_inclusion p _

theorem representative (p : ℕ) (x : A.Raw p) (hx : A.Closed p x) :
    ∃! a : A.Tang p, ∃ y, A.delta p y = x - A.includeAt p a := by
  have each (c : A.face) : ∃! z : (A.chart c).tang p, ∃ y,
      (A.chart c).family.delta p y = x c - (A.chart c).family.inclusion p z := by
    cases p with
    | zero => exact (A.chart c).family.graded_zero (x c)
    | succ p =>
      change A.delta p x = 0 at hx
      exact (A.chart c).family.graded_succ p (x c) (congrFun hx c)
  choose a y he using fun c => (each c).exists
  refine ⟨a,⟨y,funext he⟩,?_⟩
  rintro b ⟨u,hu⟩
  exact funext fun c => (each c).unique ⟨u c,congrFun hu c⟩ ⟨y c,he c⟩

end Atlas
end
end Commuting.Vanishing
