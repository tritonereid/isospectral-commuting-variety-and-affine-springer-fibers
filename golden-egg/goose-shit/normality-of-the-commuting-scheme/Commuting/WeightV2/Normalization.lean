import Mathlib.RingTheory.FractionalIdeal.Operations
import Commuting.WeightV2.Conductor
import Commuting.OrbitScale
import Commuting.FiniteNormalization

/-! The bigrading lemma for a normalized affine domain. -/
namespace Commuting.WeightV2
open Submodule Normalize
open scoped nonZeroDivisors
noncomputable section
variable (k A : Type*) [Field k] [CommRing A] [Algebra k A] [IsDomain A]

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

abbrev inclusion := IsScalarTower.toAlgHom k A (Normalize.Ring A)

theorem denominator [Module.Finite A (Normalize.Ring A)] :
    ∃ d, d ∈ conduct (inclusion k A).range.toSubmodule ∧ d ≠ 0 := by
  have fg : (Normalize.Ring A).toSubmodule.FG :=
    Module.Finite.iff_fg.mp (inferInstance : Module.Finite A (Normalize.Ring A))
  obtain ⟨d,hd,h⟩ := FractionalIdeal.isFractional_of_fg (S := A⁰) fg
  refine ⟨algebraMap A (Normalize.Ring A) d,fun z => ?_,fun he => ?_⟩
  · obtain ⟨a,ha⟩ := h z.val z.property
    rw [Algebra.smul_def] at ha
    exact ⟨a,Subtype.ext ha⟩
  exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A (FractionRing A))
    hd (congrArg Subtype.val he)

variable {k A} (σ : Tor k →* (A ≃+* A))
    (hk : ∀ g r, σ g (algebraMap k A r) = algebraMap k A r)

def base (g : Tor k) : A ≃ₐ[k] A :=
  AlgEquiv.ofRingEquiv (f := σ g) (hk g)

def normal (g : Tor k) : Normalize.Ring A ≃ₐ[k] Normalize.Ring A :=
  AlgEquiv.ofRingEquiv (f := Normalize.action σ g) (by
    intro r
    rw [IsScalarTower.algebraMap_apply k A (Normalize.Ring A),Normalize.action_base,hk])

theorem induced (g : Tor k) (a : A) :
    normal σ hk g (inclusion k A a) = inclusion k A (base σ hk g a) :=
  Normalize.action_base σ g a

theorem graded (h : ∀ a, a ∈ parts (lin (base σ hk))) :
    (inclusion k A).range.toSubmodule ≤ parts (lin (normal σ hk)) := by
  rintro _ ⟨a,rfl⟩
  change inclusion k A a ∈ parts (lin (normal σ hk))
  obtain ⟨s,f,hf,he⟩ := decomposition _ a (h a)
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro i _
  apply (le_iSup (W (normal σ hk)) i)
  rw [mem_W]
  intro g
  rw [induced,(mem_W _ _ _).mp (hf i) g,map_smul]

theorem normalized [CharZero k] [Algebra.FiniteType k A]
    (h : ∀ a, a ∈ parts (lin (base σ hk))) :
    Submodule.span k {x : Normalize.Ring A | ∃ i, x ∈ W (normal σ hk) i} = ⊤ := by
  letI := Normalize.finite k A
  refine saturation (normal σ hk) (inclusion k A).range.toSubmodule ?_
    (graded σ hk h) (denominator k A)
  rintro g _ ⟨a,rfl⟩
  exact ⟨_,(induced σ hk g a).symm⟩

end
end Commuting.WeightV2
