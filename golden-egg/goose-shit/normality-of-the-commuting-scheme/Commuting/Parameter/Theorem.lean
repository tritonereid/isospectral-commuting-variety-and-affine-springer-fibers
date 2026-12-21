import Commuting.Parameter.Finite
import Commuting.Parameter.Flag
import Commuting.Reduction

namespace Commuting.Paper
open CategoryTheory
noncomputable section
universe u v w v' w'
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L) (P : OrbitData k L G)
    {C : Type v} [Category.{w} C] (𝔻 : Cᵒᵖ ⥤ C)
    (T : Type u) [CommRing T] [Nontrivial T]
    [Algebra (P.imageRing e) T] [Module.Finite (P.imageRing e) T]
    [Algebra (Ambient ι k) T] [IsScalarTower (Ambient ι k) (P.imageRing e) T]

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1600000

def assemble [IsDomain (P.imageRing e)] [IsNoetherianRing (P.imageRing e)]
    (q : P.Parameters e)
    (I : letI := q.ambient; Ginzburg.Parameter.Flag e q.Ring (P.imageRing e) T 𝔻) :
    HodgeFlag e (P.imageRing e) T 𝔻 := by
  letI := q.ambient
  letI := q.support
  letI := q.finite_support
  letI : Algebra q.Ring T :=
    ((algebraMap (Ambient ι k) T).comp (algebraMap q.Ring (Ambient ι k))).toAlgebra
  letI : IsScalarTower q.Ring (Ambient ι k) T :=
    IsScalarTower.of_algebraMap_eq (R := q.Ring) (S := Ambient ι k) (A := T) (fun _ => rfl)
  letI : IsScalarTower q.Ring (P.imageRing e) T :=
    IsScalarTower.of_algebraMap_eq (R := q.Ring) (S := P.imageRing e) (A := T)
      (fun x => IsScalarTower.algebraMap_apply (Ambient ι k) (P.imageRing e) T (q.map x))
  exact I.comparison q.cm

variable {W : Type*} [Group W] [Fintype W] [DecidableEq W] [Group G]

attribute [local instance] imageTower

/-- Combined reduction, using a duality comparison over the polynomial
parameter ring instead of taking negative vanishing and full depth as
inputs. The conclusion includes the local depth = dimension formulation. -/
theorem parameterGeometry (U : P.RegularAction) (V : P.Representatives W)
    (chevalley : P.Chevalley e V.reparam) :
    letI := P.image_domain e U
    letI := P.noetherian e V.reparam chevalley
    let q := P.parameters e V.reparam chevalley
    letI := q.ambient
    ∀ (I : Ginzburg.Parameter.Flag e q.Ring (P.imageRing e) T 𝔻),
      let J := assemble e P 𝔻 T q I
      ∀ (s : LocalSheets.{u,v',w',_} e W J.tau),
      (∀ i : ℤ, i ≠ 0 → Limits.IsZero (I.N.homology i)) ∧
      Nonempty (T ≃ₐ[P.imageRing e] P.normalized e) ∧
      (∀ z : Coord e, J.restriction z = P.pullback e z) ∧
      (∃ c : kˣ, ∀ a b, s.reg a ∨ s.reg b → ∀ f : W → k,
        s.fiber a b f = (c:k) * Algebra.trace k (W → k) f) ∧
      (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e)) ∧
      P.DensePairs e ∧ LocalCM (P.normalized e) ∧ LocalCM (Coord e) ∧
      Conclusion e P V.reparam := by
  letI := P.image_domain e U
  letI := P.noetherian e V.reparam chevalley
  let q := P.parameters e V.reparam chevalley
  letI := q.ambient
  intro q₀ I J s
  obtain ⟨hr,hs,hp,hd,hcm,hg⟩ := localGeometry e P 𝔻 T U V chevalley J s
  exact ⟨J.Z.vanish,⟨J.rankOne.compare⟩,hr,hs,hp,hd,hcm.to_local,hg.2.2.2.to_local,hg⟩

end
end Commuting.Paper
