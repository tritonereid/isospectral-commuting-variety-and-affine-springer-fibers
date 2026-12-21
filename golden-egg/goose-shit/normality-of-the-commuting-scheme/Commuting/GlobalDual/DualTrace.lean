import Commuting.GlobalDual.DualClasses
import Commuting.GlobalDual.Volume

/-! Transpose of the restriction on the top Koszul element. Its
natural domain is the degree-zero cohomology of the shifted dual. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {Y : Koszul.Complex A} {d : ℕ} (v : low Y d) (h : Closed (algebraMap A B) Y d v)

abbrev functional (z : Z (dual Y d) 0) : Dual A (low Y d) := z.val

def restrictCycle : Z (dual Y d) 0 →ₗ[A] B :=
  (Algebra.linearMap A B).comp ((Module.Dual.eval A _ v).comp (Z (dual Y d) 0).subtype)

include h in
theorem restrictCycle_kills :
    LinearMap.range (boundary (dual Y d)) ≤ LinearMap.ker (restrictCycle (B := B) v) := by
  rintro _ ⟨z,rfl⟩
  exact h z

def read : Dzero Y d →ₗ[A] B :=
  ((LinearMap.range (boundary (dual Y d))).liftQ (restrictCycle v)
    (restrictCycle_kills v h)).comp (identify (dual Y d)).hom.hom

theorem read_class (z : Z (dual Y d) 0) :
    read v h (classMap _ z) = algebraMap A B (functional z v) := by
  have hz : (identify (dual Y d)).hom.hom (classMap _ z) =
      (LinearMap.range (boundary (dual Y d))).mkQ z :=
    (identify (dual Y d)).toLinearEquiv.apply_symm_apply _
  rw [read,LinearMap.comp_apply,hz]
  rfl

end

variable {k L ι V : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)} {d : ℕ}
    (ρ : Restriction e Y)
namespace Restriction

def readAt (α : Fin d → Dual k L) : Dzero Y d →ₗ[Ambient ι k] Coord e :=
  read (ρ.f d (ordered e α)) (ρ.ordered_closed (algebraMap _ (Coord e))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx) α)

theorem readAt_class (α : Fin d → Dual k L) (z : Z (dual Y d) 0) :
    ρ.readAt α (classMap _ z) =
      Ideal.Quotient.mk _ (functional z (ρ.f _ (ordered e α))) :=
  read_class _ _ z

def dualTrace : Dzero Y (Fintype.card ι) →ₗ[Ambient ι k] Coord e :=
  ρ.readAt (volumeForms e)

theorem dualTrace_scale [DecidableEq ι] (α : Fin (Fintype.card ι) → Dual k L)
    (z : Dzero Y (Fintype.card ι)) :
    ρ.readAt α z = Ideal.Quotient.mk _ ((coeffBasis ι k).det (form e ∘ α)) * ρ.dualTrace z := by
  obtain ⟨x,rfl⟩ := classMap_surj _ z
  rw [dualTrace,readAt_class,readAt_class,← map_mul]
  exact congrArg (Ideal.Quotient.mk _) (volume_eval e α ((functional x).comp (ρ.f _)))

theorem dualTrace_agrees (P : Y ⟶ dual Y (Fintype.card ι)) (z : Y.homology 0) :
    ρ.dualTrace (homologyMap P 0 z) = ρ.trace P z := by
  obtain ⟨x,rfl⟩ := classMap_surj _ z
  let y : Z (dual Y (Fintype.card ι)) 0 :=
    ⟨P.f 0 x.val,by
      have he := ConcreteCategory.congr_hom (P.comm 0 1) x.val
      change _ = P.f 1 (up Y 0 x.val) at he
      rw [x.property,map_zero] at he
      exact he⟩
  rw [homologyMap_class P x y rfl,dualTrace,readAt_class,trace_class]
  rfl

variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ} {φ : Ambient ι k →+* k} {j : V →ₗ[k] L}
    (q : Evaluation ρ φ j (finrank k V)) (s : Transverse φ j e)
    (π : Coord e →+* k) (he : ∀ f, π (Ideal.Quotient.mk _ f) = φ f)
    (hs : Function.Surjective φ) (hp : Perfect Y)
    (p : Positive (dual Y (Fintype.card ι)))

include s he hs hp p in
theorem dual_local :
    ∃ z : Dzero Y (Fintype.card ι), π (ρ.dualTrace z) ≠ 0 ∧
      ∀ (u : Y ⟶ Y) (c : k), q.Eigen u c →
        π (ρ.dualTrace (pull u _ z)) = c * π (ρ.dualTrace z) := by
  classical
  have hφ : bracketIdeal e ≤ RingHom.ker φ := by
    intro f hf
    rw [RingHom.mem_ker,← he,Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]
  obtain ⟨α,μ,hμ,hm⟩ := transverse_top s q hp hφ
  obtain ⟨f,hf,hx⟩ := μ.correct hs hp p
  let x : Z (dual Y (Fintype.card ι)) 0 := ⟨f,hf⟩
  let z := classMap _ x
  let v := ρ.f _ (ordered e α)
  have hh : π (ρ.readAt α z) = μ.eval v := by
    dsimp only [z]
    rw [readAt_class,he]
    exact hx v
  have hn : π (ρ.readAt α z) ≠ 0 := hh.symm ▸ hμ
  rw [dualTrace_scale,map_mul] at hn
  refine ⟨z,right_ne_zero_of_mul hn,fun u c hu => ?_⟩
  have hu' : π (ρ.readAt α (pull u _ z)) = c * π (ρ.readAt α z) := by
    rw [hh]
    dsimp only [z]
    rw [pull_self,readAt_class,he]
    exact (hx (negAction u _ v)).trans (hm u c hu)
  rw [dualTrace_scale,dualTrace_scale,map_mul,map_mul,mul_left_comm c] at hu'
  exact mul_left_cancel₀ (left_ne_zero_of_mul hn) hu'

end Restriction
end
end Commuting.GlobalDual
