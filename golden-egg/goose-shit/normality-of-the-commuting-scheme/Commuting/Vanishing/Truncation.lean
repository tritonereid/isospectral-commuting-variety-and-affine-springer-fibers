import Commuting.Vanishing.Origin

/-! A version avoiding finite generation of cohomology. Weight
truncations exist termwise on Čech complexes with a polynomial
fibre and a homogeneous Koszul differential. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex Submodule
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (xs : List R)

/-- Projection onto the summands of weights strictly less than n.
No linearity over the polynomial ring is expected. -/
structure Weights where
  cut : ∀ (i : ℤ) (_ : ℕ), K.X i →+ K.X i
  zero : ∀ i x, cut i 0 x = 0
  full : ∀ i x, ∃ n : ℕ, ∀ m ≥ n, cut i m x = x
  shift : ∀ i n y, y ∈ xs → ∀ x, cut i (n+1) (y • x) = y • cut i n x
  chain : ∀ i j n, i+1=j → ∀ x, cut j n (K.d i j x) = K.d i j (cut i n x)

namespace Weights
variable {K xs} (P : Weights K xs)

theorem cut_boundary (i : ℤ) (n : ℕ) {x : K.X i} (h : x ∈ B K i) : P.cut i n x ∈ B K i := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨P.cut (i-1) n u,(P.chain _ _ n (by omega) u).symm⟩

theorem cut_multiples (i : ℤ) (n : ℕ) (s : Set R) (hs : ∀ y ∈ s, y ∈ xs)
    (ih : ∀ x ∈ Z K i, P.cut i n x ∈ B K i)
    {v : K.X i} (hv : v ∈ Ideal.span s • Z K i) : P.cut i (n+1) v ∈ B K i := by
  refine smul_induction_on hv ?_ (fun x y hx hy => ?_)
  · intro r hr
    change r ∈ Submodule.span R s at hr
    induction hr using Submodule.span_induction with
    | mem y hy =>
      intro x hx
      rw [P.shift _ _ _ (hs _ hy)]
      exact (B K i).smul_mem _ (ih x hx)
    | zero => intro x _; rw [zero_smul,map_zero]; exact zero_mem _
    | add a b _ _ ha hb =>
      intro x hx
      rw [add_smul,map_add]
      exact (B K i).add_mem (ha x hx) (hb x hx)
    | smul a b _ hb =>
      intro x hx
      rw [smul_eq_mul,mul_comm,mul_smul]
      exact hb _ ((Z K i).smul_mem a hx)
  · rw [map_add]
    exact (B K i).add_mem hx hy

include P in
theorem vanish (i : ℤ) (h : Exhausted K i (Ideal.span {x | x ∈ xs})) :
    Limits.IsZero (K.homology i) := by
  suffices all : ∀ n, ∀ x ∈ Z K i, P.cut i n x ∈ B K i by
    apply (exact_iff K i).mpr
    intro x hx
    obtain ⟨n,hn⟩ := P.full i x
    simpa only [hn n le_rfl] using all n x hx
  intro n
  induction n with
  | zero =>
    intro x _
    rw [P.zero]
    exact zero_mem _
  | succ n ih =>
    intro x hx
    obtain ⟨b,hb,v,hv,rfl⟩ := mem_sup.mp (h hx)
    rw [map_add]
    exact (B K i).add_mem (P.cut_boundary i _ hb)
      (P.cut_multiples _ _ _ (fun _ h => h) ih hv)

include P in
theorem positive (b : ℤ) (hb : Above K b) (h : Positive (Koszul.tensor K xs)) : Positive K := by
  suffices aux : ∀ n : ℕ, ∀ i : ℤ, 0 < i → b < i + n → Limits.IsZero (K.homology i) from
    fun i hi => aux b.toNat i hi (by omega)
  intro n
  induction n with
  | zero =>
    intro i _ he
    exact hb _ (by omega)
  | succ n ih =>
    intro i hi he
    exact P.vanish i (descend K i _ (fun j hj => ih j (by omega) (by omega)) xs
      (fun x hx => Ideal.subset_span hx) (h i hi))

end Weights
end
end Commuting.Vanishing
