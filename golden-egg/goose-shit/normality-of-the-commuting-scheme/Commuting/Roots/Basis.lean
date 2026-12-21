import Commuting.Roots.Parts
import Commuting.Transverse

/-! A single basis of the normal fibre diagonalizes the adjoint
endomorphisms of all elements of the Cartan, before a regular element
is chosen. -/
namespace Commuting.Flag
open LieAlgebra LieModule Module
noncomputable section
universe u v
variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (b : LieSubalgebra k L) (p : (H → k) → Prop)

def images : Set (Normal b) :=
  {z | ∃ (α : Roots H) (x : L), p α.val ∧ x ∈ rootSpace H α ∧ b.toSubmodule.mkQ x = z}

structure JointBasis where
  ι : Type v
  [finite : Fintype ι]
  e : Basis ι k (Normal b)
  root : ι → Roots H
  lift : ι → L
  cond : ∀ i, p (root i).val
  mem : ∀ i, lift i ∈ rootSpace H (root i).val
  proj : ∀ i, b.toSubmodule.mkQ (lift i) = e i

variable [FiniteDimensional k L] [IsTriangularizable k H L] (inc : H ≤ b)
    (cond : ∀ α : Roots H, ¬ p α.val → ∀ x ∈ rootSpace H α.val, x ∈ b)

include inc cond in
theorem span_images : Submodule.span k (images b p) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := b.toSubmodule.mkQ_surjective z
  have hx : x ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  suffices ∀ v ∈ (⨆ α, rootSpace H α), b.toSubmodule.mkQ v ∈ Submodule.span k (images b p) from
    this _ hx
  intro v hv
  induction hv using LieSubmodule.iSup_induction' with
  | mem α v hv =>
    have trivialImage (h : v ∈ b) : b.toSubmodule.mkQ v ∈ Submodule.span k (images b p) := by
      rw [show b.toSubmodule.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h]
      exact Submodule.zero_mem _
    by_cases hn : v = 0
    · exact trivialImage (hn.symm ▸ b.zero_mem)
    by_cases hα : α = 0
    · rw [hα,rootSpace_zero_eq] at hv
      exact trivialImage (inc hv)
    let r : Roots H := ⟨⟨α,root_of_ne H hv hn⟩,hα⟩
    by_cases hr : p α
    · exact Submodule.subset_span ⟨r,v,hr,hv,rfl⟩
    · exact trivialImage (cond r hr v hv)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

include inc cond in
theorem jointBasis_exists : Nonempty (JointBasis b p) := by
  classical
  obtain ⟨S,hS,hspan,hli⟩ := exists_linearIndependent k (images b p)
  have le : ⊤ ≤ Submodule.span k (Set.range (Subtype.val : S → Normal b)) := by
    rw [Subtype.range_val,hspan,span_images b p inc cond]
  letI := hli.finite
  letI := Fintype.ofFinite S
  let e := Basis.mk hli le
  have he (i : S) : ∃ (α : Roots H) (x : L), p α.val ∧ x ∈ rootSpace H α.val ∧
      b.toSubmodule.mkQ x = e i := by
    rw [show e i = i.val from Basis.mk_apply _ _ i]
    exact hS i.property
  choose α x hp hx h using he
  exact ⟨⟨S,e,α,x,hp,hx,h⟩⟩

namespace JointBasis
attribute [instance] finite
variable {b p} (J : JointBasis b p) (D : Diagonal H) (h : H) (reg : Regular H h)
omit [FiniteDimensional k L] [IsTriangularizable k H L]

def units (i : J.ι) : kˣ := Units.mk0 (J.root i |>.val h) (reg _)

include D in
theorem simultaneous (i : J.ι) :
    normalAd b ⟨h,inc h.property⟩ (J.e i) = (J.root i).val h • J.e i := by
  rw [← J.proj,normalAd_mk,D (J.mem i),map_smul]

include D in
theorem eigen (i : J.ι) :
    normalAd b ⟨h,inc h.property⟩ (J.e i) = (J.units h reg i : k) • J.e i :=
  J.simultaneous inc D h i

include inc J D reg in
theorem commuting (y : L) (hy : ⁅(h:L),y⁆ = 0) : y ∈ b := by
  classical
  exact partner b ⟨h,inc h.property⟩ J.e (J.units h reg) (J.eigen inc D h reg) y hy

include D reg in
theorem quasi [DecidableEq J.ι] (K : Koszul.Complex (MvPolynomial J.ι k))
    [∀ i, Module.Flat (MvPolynomial J.ι k) (K.X i)] :
    Ideal.span (Set.range (Koszul.transverse (matrix b ⟨h,inc h.property⟩ J.e))) =
      Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := J.ι))) ∧
    QuasiIso (Koszul.project K (normalEquations b ⟨h,inc h.property⟩ J.e)) :=
  sheet _ _ _ (J.units h reg) (J.eigen inc D h reg) K

end JointBasis
end
end Commuting.Flag
