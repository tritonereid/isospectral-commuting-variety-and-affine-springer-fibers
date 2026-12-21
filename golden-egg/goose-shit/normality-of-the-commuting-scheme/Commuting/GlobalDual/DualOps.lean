import Commuting.GlobalDual.DualTrace
import Commuting.Reduction

/-! The transpose is tested against the operators on the dual
cohomology directly. Their action is contravariant. No commutation
of the chosen chain representatives is required. -/
namespace Commuting.GlobalDual
open CategoryTheory Module Ginzburg.Parameter
noncomputable section
universe u
section
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {d : ℕ}
    {Y : Koszul.Complex A} (J : T ≃ₗ[A] Dzero Y d) (u : Y ⟶ Y) (t : T)

def Acts : Prop := ∀ z, pull u d (J z) = J (t * z)

namespace Acts
variable {J u t} {v : Y ⟶ Y} {w : T}

theorem add (h : Acts J u t) (h' : Acts J v w) : Acts J (u + v) (t + w) := by
  intro z
  rw [pull_add,h,h',add_mul,map_add]

theorem mul (h : Acts J u t) (h' : Acts J v w) : Acts J (u ≫ v) (t * w) := by
  intro z
  rw [pull_comp,h',h,mul_assoc]

theorem scalar (J : T ≃ₗ[A] Dzero Y d) (a : A) : Acts J (a • 𝟙 Y) (algebraMap A T a) := by
  intro z
  rw [pull_smul_id,← Algebra.smul_def,map_smul]

end Acts
end

variable {k L ι G T V : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    (O : OrbitData k L G) [CommRing T] [Algebra (Ambient ι k) T] [Algebra (O.imageRing e) T]
    (J : T ≃ₗ[Ambient ι k] Dzero Y (Fintype.card ι))
attribute [local instance] Paper.ambientImage
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

structure DualMarkings where
  left : Dual k O.t → (Y ⟶ Y)
  right : Dual k O.t → (Y ⟶ Y)
  left_act : ∀ ℓ, Acts J (left ℓ) (algebraMap _ T (O.leftForm e ℓ))
  right_act : ∀ ℓ, Acts J (right ℓ) (algebraMap _ T (O.rightForm e ℓ))

namespace DualMarkings
variable {O J} (M : DualMarkings (e := e) O J) (p : O.Param)
    [AddCommGroup V] [Module k V] {ρ : Restriction e Y} {j : V →ₗ[k] L} {r : ℕ}
    (q : Evaluation ρ (pairEval e (O.first p) (O.second p)).toRingHom j r)
    [IsScalarTower (Ambient ι k) (O.imageRing e) T]

theorem all
    (hl : ∀ ℓ, q.Eigen (M.left ℓ) (ℓ p.2.1))
    (hr : ∀ ℓ, q.Eigen (M.right ℓ) (ℓ p.2.2)) (f : O.imageRing e) :
    ∃ u, Acts J u (algebraMap (O.imageRing e) T f) ∧ q.Eigen u (f.val p) := by
  let Q : O.imageRing e → Prop := fun f => ∃ u, Acts J u (algebraMap _ T f) ∧ q.Eigen u (f.val p)
  have ha (z : Coord e) : Q (O.projection e z) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change ∃ u, Acts J u (algebraMap _ T (algebraMap (Ambient ι k) (O.imageRing e) a)) ∧ _
    rw [← IsScalarTower.algebraMap_apply (Ambient ι k) (O.imageRing e) T]
    exact ⟨_,Acts.scalar J a,fun w _ => q.out.map_smulₛₗ a w⟩
  change Q f
  obtain ⟨f,hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ((⟨z,rfl⟩|⟨ℓ,rfl⟩)|⟨ℓ,rfl⟩)
    · exact ha z
    · exact ⟨_,M.left_act ℓ,hl ℓ⟩
    · exact ⟨_,M.right_act ℓ,hr ℓ⟩
  | algebraMap c =>
    change Q (algebraMap k (O.imageRing e) c)
    rw [← O.projection_constant]
    exact ha _
  | add x y hx hy ihx ihy =>
    obtain ⟨u,hu,he⟩ := ihx
    obtain ⟨v,hv,hf⟩ := ihy
    change ∃ w, Acts J w (algebraMap _ T ((⟨x,hx⟩ : O.imageRing e) + ⟨y,hy⟩)) ∧
      q.Eigen w (x p + y p)
    rw [map_add]
    refine ⟨_,hu.add hv,fun w hw => ?_⟩
    change q.out (negAction u r w + negAction v r w) = _
    rw [map_add,he _ hw,hf _ hw,add_smul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨u,hu,he⟩ := ihx
    obtain ⟨v,hv,hf⟩ := ihy
    change ∃ w, Acts J w (algebraMap _ T ((⟨x,hx⟩ : O.imageRing e) * ⟨y,hy⟩)) ∧
      q.Eigen w (x p * y p)
    rw [map_mul]
    refine ⟨_,hu.mul hv,fun w hw => ?_⟩
    change q.out (negAction v r (negAction u r w)) = _
    rw [hf _ (closed_action u hw),he _ hw,mul_smul,smul_comm]

variable [FiniteDimensional k V]
    (q' : Evaluation ρ (pairEval e (O.first p) (O.second p)).toRingHom j (finrank k V))
    (s : Transverse (pairEval e (O.first p) (O.second p)).toRingHom j e)
    (hp : Perfect Y) (hd : Positive (dual Y (Fintype.card ι)))

include s hp hd in
theorem detects
    (hl : ∀ ℓ, q'.Eigen (M.left ℓ) (ℓ p.2.1))
    (hr : ∀ ℓ, q'.Eigen (M.right ℓ) (ℓ p.2.2)) :
    ∃ z : T, (O.projection e (ρ.dualTrace (J z))).val p ≠ 0 ∧
      ∀ f : O.imageRing e,
        (O.projection e (ρ.dualTrace (J (algebraMap _ T f * z)))).val p =
        f.val p * (O.projection e (ρ.dualTrace (J z))).val p := by
  let π := point e (O.first p) (O.second p) (O.commute p)
  have hs : Function.Surjective (pairEval e (O.first p) (O.second p)).toRingHom :=
    fun c => ⟨MvPolynomial.C c,by change pairEval e _ _ _ = c; simp [pairEval]⟩
  obtain ⟨z,hz,hh⟩ := Restriction.dual_local q' s π (fun _ => rfl) hs hp hd
  obtain ⟨x,rfl⟩ := J.surjective z
  refine ⟨x,hz,fun f => ?_⟩
  obtain ⟨u,hu,he⟩ := M.all p q' hl hr f
  rw [← hu x]
  exact hh u _ he

end DualMarkings
end
end Commuting.GlobalDual
