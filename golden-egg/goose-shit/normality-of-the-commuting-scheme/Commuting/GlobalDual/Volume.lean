import Commuting.GlobalDual.Transverse

/-! A fixed Koszul volume works at every point. Point-dependent
choices of forms used by the line argument simply introduce a
determinant factor. -/
namespace Commuting.GlobalDual
open CategoryTheory Module
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) {Y : Koszul.Complex (Ambient ι k)}

def volumeForms : Fin (Fintype.card ι) → Dual k L :=
  fun i => e.coord ((Fintype.equivFin ι).symm i)

def coeffBasis (ι k : Type u) [Field k] [Fintype ι] [DecidableEq ι] :
    Basis (Fin (Fintype.card ι)) (Ambient ι k) (E ι k) :=
  (Pi.basisFun (Ambient ι k) ι).reindex (Fintype.equivFin ι)

theorem basis_eq [DecidableEq ι] : form e ∘ volumeForms e = ⇑(coeffBasis ι k) := by
  funext i j
  simp [form,volumeForms,coeffBasis,Pi.basisFun_apply,Pi.single_apply,Finsupp.single_apply,apply_ite]

theorem volume_eval [DecidableEq ι] (α : Fin (Fintype.card ι) → Dual k L)
    (f : Dual (Ambient ι k) (Wedge ι k (Fintype.card ι))) :
    f (ordered e α) = (coeffBasis ι k).det (form e ∘ α) * f (ordered e (volumeForms e)) := by
  let g := f.compAlternatingMap (exteriorPower.ιMulti (Ambient ι k) (Fintype.card ι))
  have h := DFunLike.congr_fun (g.eq_smul_basis_det (coeffBasis ι k)) (form e ∘ α)
  rw [mul_comm,ordered,ordered,basis_eq]
  exact h

namespace Restriction
variable {e} (ρ : Restriction e Y) (P : Y ⟶ dual Y (Fintype.card ι))

def trace : Y.homology 0 →ₗ[Ambient ι k] Coord e :=
  ρ.paired P (volumeForms e)

theorem trace_class (z : Ginzburg.Parameter.Z Y 0) :
    ρ.trace P (classMap Y z) =
      Ideal.Quotient.mk _ (bilinear P z.val (ρ.f _ (ordered e (volumeForms e)))) :=
  ρ.paired_class _ _ _

theorem trace_scale [DecidableEq ι] (α : Fin (Fintype.card ι) → Dual k L)
    (z : Y.homology 0) :
    ρ.paired P α z = Ideal.Quotient.mk _ ((coeffBasis ι k).det (form e ∘ α)) * ρ.trace P z := by
  obtain ⟨y,rfl⟩ := classMap_surj Y z
  rw [paired_class,trace_class,← map_mul]
  exact congrArg (Ideal.Quotient.mk _) (volume_eval e α ((bilinear P y.val).comp (ρ.f _)))

end Restriction
end
end Commuting.GlobalDual
