import Commuting.Scale
import Commuting.Weyl
namespace Commuting.OrbitData
noncomputable section
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)

def stretch (t : kˣ × kˣ) (p : P.Param) : P.Param :=
  (p.1, (t.1 : k) • p.2.1, (t.2 : k) • p.2.2)

omit [Fintype ι] in
theorem stretch_eval (u v : k) (x y : L) (p : Ambient ι k) :
    pairEval e x y (scalePoly u v p) = pairEval e (u • x) (v • y) p := by
  have he : (pairEval e x y).comp (scalePoly u v) = pairEval e (u • x) (v • y) := by
    ext i
    cases i <;> simp [pairEval,scalePoly]
  exact DFunLike.congr_fun he p

theorem simultaneous_stretch (t : kˣ × kˣ) (z : Coord e) :
    (P.simultaneous e z) ∘ P.stretch t = P.simultaneous e (dilation e t.1 t.2 z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  funext r
  change pairEval e (P.first (P.stretch t r)) (P.second (P.stretch t r)) p =
    pairEval e (P.first r) (P.second r) (scalePoly _ _ p)
  rw [stretch_eval]
  have hx : P.first (P.stretch t r) = (t.1 : k) • P.first r :=
    (P.ad r.1).toLinearEquiv.map_smul _ _
  have hy : P.second (P.stretch t r) = (t.2 : k) • P.second r :=
    (P.ad r.1).toLinearEquiv.map_smul _ _
  rw [hx,hy]

theorem image_stretch (t : kˣ × kˣ) (z : P.Param → k) (hz : z ∈ P.imageRing e) :
    z ∘ P.stretch t ∈ P.imageRing e := by
  induction hz using Algebra.adjoin_induction with
  | mem r hr =>
    apply Algebra.subset_adjoin
    rcases hr with ((⟨r,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩)
    · exact Or.inl (Or.inl ⟨_,(P.simultaneous_stretch e t r).symm⟩)
    · exact Or.inl (Or.inr ⟨(t.1 : k) • f,funext fun p => (f.map_smul _ _).symm⟩)
    · exact Or.inr ⟨(t.2 : k) • f,funext fun p => (f.map_smul _ _).symm⟩
  | algebraMap c => exact (P.imageRing e).algebraMap_mem c
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

def scaled (t : kˣ × kˣ) (z : P.imageRing e) : P.imageRing e :=
  ⟨_,P.image_stretch e t z z.property⟩

theorem scaled_one (z : P.imageRing e) : P.scaled e 1 z = z := by
  apply Subtype.ext
  funext p
  exact congrArg z.val (show P.stretch 1 p = p by simp [stretch])

theorem scaled_mul (t s : kˣ × kˣ) (z : P.imageRing e) :
    P.scaled e t (P.scaled e s z) = P.scaled e (t*s) z := by
  apply Subtype.ext
  funext p
  exact congrArg z.val (show P.stretch s (P.stretch t p) = P.stretch (t*s) p by
    simp [stretch,smul_smul,mul_comm])

def torus : (kˣ × kˣ) →* (P.imageRing e ≃+* P.imageRing e) where
  toFun t := {
    toFun := P.scaled e t
    invFun := P.scaled e t⁻¹
    left_inv := fun x => by rw [P.scaled_mul,inv_mul_cancel,P.scaled_one]
    right_inv := fun x => by rw [P.scaled_mul,mul_inv_cancel,P.scaled_one]
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  map_one' := RingEquiv.ext (P.scaled_one e)
  map_mul' s t := RingEquiv.ext (fun z => (P.scaled_mul e s t z).symm)

variable [IsDomain (P.imageRing e)]
abbrev normalizedScale := Normalize.action (P.torus e)

set_option synthInstance.maxHeartbeats 100000 in
theorem pullback_dilation (u v : kˣ) (z : Coord e) :
    P.normalizedScale e (u,v) (P.pullback e z) = P.pullback e (dilation e u v z) := by
  change Normalize.action _ _ (algebraMap _ _ (P.projection e z)) = _
  rw [Normalize.action_base]
  exact congrArg (algebraMap _ _) (Subtype.ext (P.simultaneous_stretch e (u,v) z))
end
end Commuting.OrbitData
