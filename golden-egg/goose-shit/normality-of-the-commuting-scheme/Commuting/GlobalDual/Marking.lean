import Commuting.GlobalDual.Adjoin
import Commuting.GlobalDual.LocalTrace

/-! A simultaneous test of all functions on the isospectral variety,
using only the actions of Cartan linear coordinates on the complex.
In particular, the point need not be extended to a choice of local
sheet of the finite map. -/
namespace Commuting.GlobalDual
open CategoryTheory Module Ginzburg.Parameter
noncomputable section
universe u
variable {k L ι G T V U : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    (O : OrbitData k L G)
    [CommRing T] [Algebra (Ambient ι k) T] [Algebra (O.imageRing e) T]
attribute [local instance] Paper.ambientImage
variable {d : ℕ} (P : Y ⟶ dual Y d) (J : Y.homology 0 ≃ₗ[Ambient ι k] T)

structure Markings where
  left : Dual k O.t → (Y ⟶ Y)
  right : Dual k O.t → (Y ⟶ Y)
  left_value : ∀ ℓ, Multiplies J (left ℓ) (algebraMap _ T (O.leftForm e ℓ))
  right_value : ∀ ℓ, Multiplies J (right ℓ) (algebraMap _ T (O.rightForm e ℓ))
  left_adj : ∀ ℓ, Homotopy (left ℓ ≫ P) (P ≫ dualAction (left ℓ) d)
  right_adj : ∀ ℓ, Homotopy (right ℓ ≫ P) (P ≫ dualAction (right ℓ) d)

namespace Markings
variable {O P J} (M : Markings (e := e) O P J) (p : O.Param)
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    {ρ : Restriction e Y} {j : V →ₗ[k] L} {r : ℕ}
    (q : Evaluation ρ (pairEval e (O.first p) (O.second p)).toRingHom j r)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000

structure Specializes : Prop where
  left : ∀ ℓ, q.Eigen (M.left ℓ) (ℓ p.2.1)
  right : ∀ ℓ, q.Eigen (M.right ℓ) (ℓ p.2.2)

theorem pull (h : M.Specializes p q) (i : U →ₗ[k] V) :
    M.Specializes p (q.pull i) :=
  ⟨fun ℓ => q.eigen_pull (h.left ℓ) i,fun ℓ => q.eigen_pull (h.right ℓ) i⟩

variable [IsScalarTower (Ambient ι k) (O.imageRing e) T]

theorem operator (h : M.Specializes p q) (f : O.imageRing e) :
    Operator P J q (algebraMap _ T f) (f.val p) :=
  all_operators O p P J q
    (fun ℓ => ⟨M.left ℓ,M.left_value ℓ,balanced_of_homotopy _ _ _ (M.left_adj ℓ),h.left ℓ⟩)
    (fun ℓ => ⟨M.right ℓ,M.right_value ℓ,balanced_of_homotopy _ _ _ (M.right_adj ℓ),h.right ℓ⟩) f

variable [FiniteDimensional k V]
    {P' : Y ⟶ dual Y (Fintype.card ι)} [QuasiIso P'] (M' : Markings (e := e) O P' J)
    (q' : Evaluation ρ (pairEval e (O.first p) (O.second p)).toRingHom j (finrank k V))
    (s : Transverse (pairEval e (O.first p) (O.second p)).toRingHom j e)
    (hp : Perfect Y) (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i))

include s hp van in
theorem marked_trace (h : M'.Specializes p q') :
    ∃ z : T, (O.projection e (ρ.trace P' (J.symm z))).val p ≠ 0 ∧
      ∀ f : O.imageRing e,
        (O.projection e (ρ.trace P' (J.symm (algebraMap _ T f * z)))).val p =
        f.val p * (O.projection e (ρ.trace P' (J.symm z))).val p := by
  let π := point e (O.first p) (O.second p) (O.commute p)
  have hs : Function.Surjective (pairEval e (O.first p) (O.second p)).toRingHom :=
    fun c => ⟨MvPolynomial.C c,by change pairEval e _ _ _ = c; simp [pairEval]⟩
  obtain ⟨z,hz,hh⟩ := Restriction.local_trace P' q' s π (fun _ => rfl) hs hp van
  refine ⟨J (classMap Y z),?_,fun f => ?_⟩
  · rw [J.symm_apply_apply]
    exact hz
  · obtain ⟨u,hu,hb,he⟩ := M'.operator p q' h f
    rw [← hu z,J.symm_apply_apply,J.symm_apply_apply]
    exact hh u _ hb he

end Markings
end
end Commuting.GlobalDual
