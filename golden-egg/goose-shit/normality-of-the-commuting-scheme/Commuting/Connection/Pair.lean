import Commuting.Connection.Line

/-! A common eigenline and the first diagonal contribution to the trace. -/
namespace Commuting.Connection
open Module LinearMap
noncomputable section
variable {k K V : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem common [IsAlgClosed K] [Nontrivial V] (f g : Module.End K V) (h : Commute f g) :
    ∃ (b : Line K V) (a c : K), f b.x = a • b.x ∧ g b.x = c • b.x := by
  obtain ⟨a,ha⟩ := f.exists_eigenvalue
  let P := f.eigenspace a
  haveI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr ha
  have hm : ∀ v ∈ P, g v ∈ P := by
    intro v hv
    change g v ∈ f.eigenspace a
    rw [Module.End.mem_eigenspace_iff]
    rw [← Module.End.mul_apply,h.eq,Module.End.mul_apply,Module.End.mem_eigenspace_iff.mp hv,
      map_smul]
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (g.restrict hm)
  obtain ⟨x,hx,hne⟩ := hc.exists_hasEigenvector
  have hn : (x:V) ≠ 0 := fun he => hne (Subtype.ext he)
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff K x.val).mp hn)
  let b : Line K V := ⟨x,(l x)⁻¹ • l,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hl]⟩
  exact ⟨b,a,c,Module.End.mem_eigenspace_iff.mp x.property,
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)⟩

namespace Line
variable (b : Line K V) (D : Connection δ V)
    {f g : Module.End K V} {a c : K}
    (hf : f b.x = a • b.x) (hg : g b.x = c • b.x) (h : Commute f g)
include hf hg h

omit [FiniteDimensional K V] in
theorem commute : Commute (b.lower f) (b.lower g) := by
  change b.lower f * b.lower g = _
  rw [← b.lower_mul hf,← b.lower_mul hg,h.eq]

def next := b.induced (D.adjust b.x b.l)

theorem step :
    trace K V (g * D.derivative f) = c * δ a +
      trace K b.W (b.lower g * (b.next D).derivative (b.lower f)) := by
  let E := D.adjust b.x b.l
  have hx : E.op b.x = 0 := D.adjusted b.pair
  have he : (g * E.derivative f) b.x = (c * δ a) • b.x := by
    rw [Module.End.mul_apply,b.derivative_x E hx hf,map_smul,hg,smul_smul,mul_comm]
  rw [independent D E f g h,b.trace_step he,b.lower_mul hg,b.lower_derivative E hx hf]
  rfl

end Line
end
end Commuting.Connection
