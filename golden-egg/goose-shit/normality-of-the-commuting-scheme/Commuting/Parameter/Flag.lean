import Commuting.HodgeFlag
import Commuting.Parameter.Resolution

/-! An alternative input for the short paper. In this formulation
the unit of restriction is checked before the identification with
the normalization, and no negative vanishing or depth is assumed. -/
namespace Commuting.Ginzburg.Parameter
open CategoryTheory HomologicalComplex
noncomputable section
universe u v w
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (D R S : Type u) [CommRing D] [CommRing R] [CommRing S]
    [Algebra D (Ambient ι k)] [Algebra D R] [Algebra D S] [Algebra R S]
    [Algebra (Ambient ι k) R] [Algebra (Ambient ι k) S]
    [IsScalarTower D (Ambient ι k) S] [IsScalarTower D R S]
    [IsScalarTower (Ambient ι k) R S]
    {C : Type v} [Category.{w} C] (𝔻 : Cᵒᵖ ⥤ C)

structure FlagComplex where
  H : C ⥤ ModuleCat.{u} (Ambient ι k)
  X : Paired 𝔻
  Y : Paired 𝔻
  rho : X.obj ⟶ Y.obj
  N : Koszul.Complex (Ambient ι k)
  F : FlagFiltration N
  source : H.obj X.obj ≅ (Exterior.bracketComplex e).homology 0
  target : H.obj Y.obj ≅ (F.J 0).homology 0
  id₀ : N.homology 0 ≅ ModuleCat.of (Ambient ι k) S
  unital : ((source ≪≫ Exterior.bracketHZero e).inv ≫ H.map rho ≫
    target.hom ≫ homologyMap (F.proj 0) 0 ≫ homologyMap F.bottom.hom 0 ≫ id₀.hom)
      (1 : Coord e) = (1 : S)
  resolution : Resolution D N
  positive : ∀ i : ℤ, 0 < i → Limits.IsZero (N.homology i)

structure Flag extends FlagComplex e D S 𝔻 where
  good : NormalInCodimOne R
  generic : Birational (algebraMap R S)

namespace Flag
variable {e D R S 𝔻} (I : Flag e D R S 𝔻)
    [Module.Finite D R] [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S]
    (cm : CohenMacaulay D)

def comparison : HodgeFlag e R S 𝔻 where
  H := I.H
  X := I.X
  Y := I.Y
  rho := I.rho
  N := I.N
  F := I.F
  Z := I.resolution.concentrated I.positive I.id₀
  rankOne := (I.resolution.toModel I.positive I.id₀).rankOne cm I.good I.generic
  source := I.source
  target := I.target
  unital := by
    let h := (I.resolution.toModel I.positive I.id₀).rankOne cm I.good I.generic
    exact (congrArg h.compare I.unital).trans (map_one h.compare)

include I cm in
theorem upstairs :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (I.N.homology i)) ∧
    Nonempty (I.N.homology 0 ≅ ModuleCat.of (Ambient ι k) (Normalize.Ring R)) ∧
    Nonempty (S ≃ₐ[R] Normalize.Ring R) ∧ LocalCM (Normalize.Ring R) :=
  I.resolution.comparison I.positive I.id₀ cm I.good I.generic

end Flag
end
end Commuting.Ginzburg.Parameter
