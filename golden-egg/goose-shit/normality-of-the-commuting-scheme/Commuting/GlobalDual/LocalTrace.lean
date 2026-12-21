import Commuting.GlobalDual.Volume

/-! A single zero-degree class simultaneously tests the coefficient
of every self-adjoint marking operator at a chosen point. -/
namespace Commuting.GlobalDual.Restriction
open CategoryTheory Module Ginzburg.Parameter
noncomputable section
universe u
variable {k L ι V : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] {e : Basis ι k L} {Y : Koszul.Complex (Ambient ι k)}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Restriction e Y} (P : Y ⟶ dual Y (Fintype.card ι)) [QuasiIso P]
    {φ : Ambient ι k →+* k} {j : V →ₗ[k] L}
    (q : Evaluation ρ φ j (finrank k V)) (s : Transverse φ j e)
    (π : Coord e →+* k) (he : ∀ f, π (Ideal.Quotient.mk _ f) = φ f)
    (hs : Function.Surjective φ) (hp : Perfect Y)
    (van : ∀ i : ℤ, 0 < i → Limits.IsZero (Y.homology i))

include s he hs hp van in
theorem local_trace :
    ∃ z : Z Y 0, π (ρ.trace P (classMap Y z)) ≠ 0 ∧
      ∀ (u : Y ⟶ Y) (c : k), Balanced u φ P → q.Eigen u c →
        π (ρ.trace P (classMap Y (act u z))) = c * π (ρ.trace P (classMap Y z)) := by
  classical
  have hφ : bracketIdeal e ≤ RingHom.ker φ := by
    intro f hf
    rw [RingHom.mem_ker,← he,Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]
  obtain ⟨α,μ,hμ,hm⟩ := transverse_top s q hp hφ
  obtain ⟨z,hz⟩ := μ.represents hs hp P van
  let v := ρ.f _ (ordered e α)
  have hv : Closed φ Y (Fintype.card ι) v := ρ.ordered_closed φ hφ α
  have hh : π (ρ.paired P α (classMap Y z)) = μ.eval v := by
    rw [paired_class,he]
    exact hz v hv
  have hn : π (ρ.paired P α (classMap Y z)) ≠ 0 := hh.symm ▸ hμ
  rw [trace_scale,map_mul] at hn
  refine ⟨z,right_ne_zero_of_mul hn,fun u c hu huc => ?_⟩
  have h : π (ρ.paired P α (classMap Y (act u z))) =
      c * π (ρ.paired P α (classMap Y z)) := by
    rw [hh,paired_class,he,hu z v hv,hz _ (closed_action u hv)]
    exact hm u c huc
  rw [trace_scale,trace_scale,map_mul,map_mul,mul_left_comm c] at h
  exact mul_left_cancel₀ (left_ne_zero_of_mul hn) h

end
end Commuting.GlobalDual.Restriction
