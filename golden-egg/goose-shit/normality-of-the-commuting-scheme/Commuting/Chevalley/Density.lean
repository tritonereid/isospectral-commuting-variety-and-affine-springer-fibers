import Commuting.Chevalley.Lines

/-! Zariski density of conjugates of regular Cartan elements.
Only exponentiation of nilpotent adjoints is used for the orbit
directions. No statement about commuting pairs is assumed. -/
namespace Commuting.Flag.Adjoint
open Module LieAlgebra LieModule MvPolynomial Density
noncomputable section
variable {k L G ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Group G]
    [Fintype ι] (e : Basis ι k L) (A : Adjoint k L G) (H : LieSubalgebra k L)
    [H.IsCartanSubalgebra]

def coordinates (g : G) : L ≃ₗ[k] (ι → k) :=
  (A.act g).toLinearEquiv.trans e.equivFun

omit [CharZero k] in
theorem coordinates_apply (g : G) (x : L) :
    A.coordinates e g x = ⇑(e.repr (A.act g x)) := rfl

def regularOrbit : Set (ι → k) :=
  {z | ∃ (g : G) (h : H), Regular H h ∧ A.coordinates e g h = z}

def form (g : G) (i : ι) : Dual k L := (e.coord i).comp (A.act g).toLinearEquiv.toLinearMap

omit [CharZero k] in
theorem form_apply (g : G) (i : ι) (x : L) : A.form e g i x = A.coordinates e g x i := rfl

variable [FiniteDimensional k L] [IsTriangularizable k H L] (E : A.Integrates)
    (p : MvPolynomial ι k) (hp : ∀ z ∈ A.regularOrbit e H, aeval z p = 0)
    (g : G) (a : H) (ha : Regular H a)

include hp ha in
omit [IsTriangularizable k H L] in
theorem tangent_cartan (b : H) :
    differential (A.coordinates e g a) p (A.coordinates e g b) = 0 := by
  let f : ι → Polynomial k := fun i =>
    Polynomial.C (A.coordinates e g a i) + Polynomial.X * Polynomial.C (A.coordinates e g b i)
  apply derivative_zero p f (fun i => by simp [f]) (fun i => by simp [f])
  apply cartan_line H a b ha
  intro s hs
  rw [eval_curve]
  refine hp _ ⟨g,a+s • b,hs,?_⟩
  change A.coordinates e g ((a:L) + s • (b:L)) = _
  ext i
  simp [f]
  exact mul_comm _ _

include E hp ha in
omit [IsTriangularizable k H L] [FiniteDimensional k L] in
theorem tangent_orbit (z : L) (hz : _root_.IsNilpotent (ad k L z)) :
    differential (A.coordinates e g a) p (A.coordinates e g ⁅z,(a:L)⁆) = 0 := by
  obtain ⟨n,hn⟩ := hz
  let f := fun i => expLine z (a:L) (A.form e g i) n
  apply derivative_zero p f (fun i => expLine_origin _ _ _ _) (fun i => expLine_tangent _ _ _ _)
  apply Polynomial.funext
  intro s
  rw [Polynomial.eval_zero,eval_curve]
  obtain ⟨r,hr⟩ := E (s • z) (scaled_nil z ⟨n,hn⟩ s)
  refine hp _ ⟨g*r,a,ha,?_⟩
  funext i
  rw [coordinates_apply,A.mul,hr,expLine_eval _ _ _ hn]
  rfl

include E hp ha in
theorem tangent (D : Diagonal H) (v : ι → k) :
    differential (A.coordinates e g a) p v = 0 := by
  obtain ⟨C⟩ := chamber_exists H
  obtain ⟨y,rfl⟩ := (A.coordinates e g).surjective v
  have hy : y ∈ ⨆ α, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
  induction hy using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | mem α x hx =>
    by_cases h0 : α = 0
    · rw [h0,rootSpace_zero_eq] at hx
      exact A.tangent_cartan e H p hp g a ha ⟨x,hx⟩
    by_cases hn : x = 0
    · simp [hn]
    have hne : α a ≠ 0 := ha ⟨⟨α,root_of_ne H hx hn⟩,h0⟩
    have h := A.tangent_orbit e H E p hp g a ha x (C.root_nil h0 hx)
    rw [← lie_skew,D hx a,map_neg,map_smul,map_neg,map_smul,neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hne

include E in
theorem dense_regular (D : Diagonal H) (h : ∀ (g : G) (a : H), Regular H a →
    aeval (⇑(e.repr (A.act g a))) p = 0) : p = 0 := by
  obtain ⟨a,ha⟩ := regular_exists H
  apply dense (A.regularOrbit e H) ⟨_,1,a,ha,rfl⟩ _ p
  · rintro _ ⟨g,x,hx,rfl⟩
    exact h g x hx
  · rintro q hq _ ⟨g,x,hx,rfl⟩ v
    exact A.tangent e H E q hq g x hx D v

end
end Commuting.Flag.Adjoint
