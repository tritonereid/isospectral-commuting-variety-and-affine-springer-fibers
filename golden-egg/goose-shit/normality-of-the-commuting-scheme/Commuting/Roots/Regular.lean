import Commuting.Roots.Basis
import Commuting.Roots.Projection

/-! The regular semisimple calculation in Lemma 2. For ĥ in the
Cartan the simultaneous basis can be reused as ĥ varies. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
universe u v
variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    [FiniteDimensional k L] [IsTriangularizable k H L]

/-- On the open Cartan, the centralizer is exactly the Cartan. -/
theorem centralizer (D : Diagonal H) (h : H) (reg : Regular H h) (y : L) :
    ⁅(h:L),y⁆ = 0 ↔ y ∈ H := by
  obtain ⟨J⟩ := jointBasis_exists H (fun _ : H → k => True) le_rfl
    (by intro _ he; exact False.elim (he trivial))
  exact ⟨J.commuting le_rfl D h reg y,zero_on_cartan H D h.property⟩

namespace Chamber
variable (C : Chamber H)

/-- Only negative roots are used on the quotient by b. -/
def normalBasis : JointBasis C.b (fun α => C.grade α < 0) :=
  Classical.choice (jointBasis_exists C.b (fun α => C.grade α < 0) C.cartan_le (by
    intro α h x hx
    exact C.mem (p := (0 ≤ ·)) hx (not_lt.mp h)))

theorem negative (i : C.normalBasis.ι) : C.grade (C.normalBasis.root i).val < 0 :=
  C.normalBasis.cond i

theorem lemmaTwo (D : Diagonal H) (h : H) (reg : Regular H h)
    [DecidableEq C.normalBasis.ι] (K : Koszul.Complex (MvPolynomial C.normalBasis.ι k))
    [∀ i, Module.Flat (MvPolynomial C.normalBasis.ι k) (K.X i)] :
    Ideal.span (Set.range (Koszul.transverse (matrix C.b (C.ofT h) C.normalBasis.e))) =
      Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := C.normalBasis.ι))) ∧
    QuasiIso (Koszul.project K (normalEquations C.b (C.ofT h) C.normalBasis.e)) :=
  C.normalBasis.quasi C.cartan_le D h reg K

theorem semisimple_sheet [CharZero k] [IsKilling k L] (h : H) (reg : Regular H h)
    [DecidableEq C.normalBasis.ι] (K : Koszul.Complex (MvPolynomial C.normalBasis.ι k))
    [∀ i, Module.Flat (MvPolynomial C.normalBasis.ι k) (K.X i)] :
    (∀ y : L, ⁅(h:L),y⁆ = 0 ↔ y ∈ H) ∧
    (∀ y : L, ⁅(h:L),y⁆ = 0 → y ∈ C.b) ∧
    QuasiIso (Koszul.project K (normalEquations C.b (C.ofT h) C.normalBasis.e)) :=
  ⟨centralizer (killing_diagonal H) h reg,
   fun y hy => C.cartan_le ((centralizer (killing_diagonal H) h reg y).mp hy),
   (C.lemmaTwo (killing_diagonal H) h reg K).2⟩

end Chamber
end
end Commuting.Flag
