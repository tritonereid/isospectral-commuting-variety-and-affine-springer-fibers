import Commuting.Vanishing.Support
import Commuting.Vanishing.Scaling

/-! Test the upper cohomological amplitude of a conical complex on
the derived zero fibre in any chosen collection of variables. -/
namespace Commuting.Vanishing
open CategoryTheory MvPolynomial
noncomputable section
universe u
variable {k σ : Type u} [Field k] (w : σ → ℕ)
variable (K : Koszul.Complex (MvPolynomial σ k))

/-- A lift of one dilation to the complex.  Only its semilinearity
and compatibility with consecutive differentials are needed. -/
structure Equivariant where
  act : ∀ i : ℤ, K.X i ≃+ K.X i
  scalar : ∀ (i : ℤ) (r : MvPolynomial σ k) (x : K.X i), act i (r • x) = dilate w (2:k) r • act i x
  diff : ∀ (i j : ℤ) (_ : i+1 = j) x, act j (K.d i j x) = K.d i j (act i x)

def Conical : Prop := ∀ i : ℤ, 0 < i → ∀ a ∈ ann K i, dilate w (2:k) a ∈ ann K i

theorem Equivariant.conical (E : Equivariant w K) : Conical w K := by
  intro i _ a ha
  rw [mem_ann] at ha ⊢
  intro x hx
  obtain ⟨u,rfl⟩ := (E.act i).surjective x
  have hu : u ∈ Z K i := by
    apply (E.act (i+1)).injective
    rw [E.diff i (i+1) rfl,map_zero]
    exact hx
  obtain ⟨v,hv⟩ := ha _ hu
  exact ⟨E.act (i-1) v,((E.diff (i-1) i (by omega) v).symm.trans
    (congrArg (E.act i) hv)).trans (E.scalar i a u)⟩

/-- The required coherence is solely in strictly positive degrees. -/
structure Coherent : Prop where
  finite : ∀ i : ℤ, 0 < i → Module.Finite (MvPolynomial σ k) (K.homology i)
  bounded : ∃ b : ℤ, Above K b

def Positive {R : Type u} [CommRing R] (L : Koszul.Complex R) : Prop :=
  ∀ i : ℤ, 0 < i → Limits.IsZero (L.homology i)

variable [CharZero k] (xs : List (MvPolynomial σ k)) (hz : ∀ x ∈ xs, dilate w (0 : k) x = 0)
    (closed : Conical w K) (coh : Coherent K)

include hz closed coh in
theorem top_vanish (i : ℤ) (hi : 0 < i) (above : Above K i)
    (h : Limits.IsZero ((Koszul.tensor K xs).homology i)) : Limits.IsZero (K.homology i) := by
  let I := RingHom.ker (dilate w (0:k))
  have hI : ∀ x ∈ xs, x ∈ I := hz
  letI := coh.finite i hi
  obtain ⟨a,ha,e⟩ := annihilator K i I (descend K i I above xs hI h)
  have hv := extract_zero w (ann K i) (closed i hi) a ha
  change dilate w (0:k) (a-1) = 0 at e
  rw [map_sub,map_one,sub_eq_zero] at e
  rwa [e,one_mem_iff] at hv

include hz closed coh in
theorem positive (h : Positive (Koszul.tensor K xs)) : Positive K := by
  obtain ⟨b,hb⟩ := coh.bounded
  suffices aux : ∀ n : ℕ, ∀ i : ℤ, 0 < i → b < i + n → Limits.IsZero (K.homology i) from
    fun i hi => aux b.toNat i hi (by omega)
  intro n
  induction n with
  | zero =>
    intro i _ he
    exact hb _ (by omega)
  | succ n ih =>
    intro i hi he
    exact top_vanish w K xs hz closed coh i hi (fun j hj => ih j (by omega) (by omega)) (h i hi)

variable {U V : Type u}

def secondWeight : U ⊕ V → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem positive_second (K : Koszul.Complex (MvPolynomial (U ⊕ V) k))
    (closed : Conical secondWeight K) (coh : Coherent K) (ys : List V)
    (h : Positive (Koszul.tensor K (ys.map (fun v => X (.inr v))))) : Positive K := by
  apply positive secondWeight K _ _ closed coh h
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  simp [secondWeight]

end
end Commuting.Vanishing
