import Commuting.Vanishing.Forms

/-! A convenient formulation for the excess bundle. The representative
inclusion only has to commute with restrictions modulo boundaries. It
need not be linear over the polynomial ring of the eliminated variables. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

namespace Double
variable (D : Double R) (p : ℤ) (H : Koszul.Complex S)

structure Section where
  rep : ∀ i q : ℤ, q-i=p → H.X q → Z (D.col q) i
  zero : ∀ i q e, rep i q e 0 = 0
  unique : ∀ i q e (x : Z (D.col q) i),
    ∃! a, x.val - (rep i q e a).val ∈ B (D.col q) i
  natural : ∀ i j q r (hi : i+1=j) (hq : q+1=r) (e : q-i=p) (a : H.X q),
    D.h i j q r (rep i q e a).val - (rep j r (by omega) (H.d q r a)).val ∈ B (D.col r) j

variable {D p H}

theorem h_boundary (i j q r : ℤ) (hi : i+1=j) (hq : q+1=r)
    {x : (D.col q).X i} (hx : x ∈ B (D.col q) i) :
    D.h i j q r x ∈ B (D.col r) j := by
  obtain ⟨u,rfl⟩ := hx
  have he := D.anti (i-1) i j q r (by omega) hi hq u
  have hs : ∀ n : ℤ, n=i → ∃ y, (D.col r).d n j y =
      D.h i j q r ((D.col q).d (i-1) i u) := by
    rintro _ rfl
    exact ⟨-D.h _ _ _ _ u,(map_neg _ _).trans (neg_eq_of_add_eq_zero_right he)⟩
  exact hs (j-1) (by omega)

namespace Section
variable (P : Section D p H)

def read (i q : ℤ) (e : q-i=p) (x : Z (D.col q) i) : H.X q :=
  (P.unique i q e x).exists.choose

theorem read_rep (i q : ℤ) (e : q-i=p) (x : Z (D.col q) i) :
    x.val - (P.rep i q e (P.read i q e x)).val ∈ B (D.col q) i :=
  (P.unique i q e x).exists.choose_spec

theorem read_eq_zero (i q : ℤ) (e : q-i=p) (x : Z (D.col q) i) (h : x.val ∈ B (D.col q) i) :
    P.read i q e x = 0 := by
  apply (P.unique i q e x).unique (P.read_rep _ _ _ x)
  rw [P.zero,Submodule.coe_zero,sub_zero]
  exact h

theorem read_h (i j q r : ℤ) (hi : i+1=j) (hq : q+1=r) (e : q-i=p) (x : Z (D.col q) i) :
    P.read j r (by omega) (D.onCycles i j q r hi hq x) = H.d q r (P.read i q e x) := by
  apply (P.unique j r _ _).unique (P.read_rep _ _ _ _)
  have hb := h_boundary i j q r hi hq (P.read_rep i q e x)
  rw [map_sub] at hb
  have hu := (B (D.col r) j).add_mem hb (P.natural i j q r hi hq e (P.read i q e x))
  rw [sub_add_sub_cancel] at hu
  exact hu

include P in
theorem eliminate {i q : ℤ} (e : q-i=p) (zero : Limits.IsZero (H.homology q)) :
    D.Eliminate i q := by
  intro x hx hh
  let y : Z (D.col q) i := ⟨x,hx⟩
  have hz : H.d q (q+1) (P.read i q e y) = 0 := by
    rw [← P.read_h i (i+1) q (q+1) rfl rfl e]
    exact P.read_eq_zero _ _ _ _ hh
  obtain ⟨a,ha⟩ := (exact_iff H q).mp zero hz
  change H.d (q-1) q a = P.read i q e y at ha
  have e' : q-1-(i-1)=p := by omega
  have hb := P.natural (i-1) i (q-1) q (by omega) (by omega) e' a
  rw [ha] at hb
  have h := (B (D.col q) i).sub_mem (P.read_rep i q e y) hb
  rw [sub_sub_sub_cancel_right] at h
  obtain ⟨b,hb⟩ := h
  exact ⟨P.rep _ _ e' a,b,eq_sub_iff_add_eq.mp hb⟩

end Section
end Double

structure Excess (D : Double R) (d : ℕ) (Ω : ℕ → Koszul.Complex S) where
  bound : ℤ
  cover : D.FiniteCover bound
  outside : ∀ i q : ℤ, q-i < 0 ∨ (d:ℤ) < q-i → Limits.IsZero ((D.col q).homology i)
  sectionAt : ∀ p : ℕ, p ≤ d → D.Section p (Ω (d-p))

theorem Excess.positive {D : Double R} {d : ℕ} {Ω : ℕ → Koszul.Complex S}
    (P : Excess D d Ω) (vanish : Nakano d Ω) : Positive D.total := by
  apply D.positive P.bound P.cover
  intro i hi q
  by_cases he : q-i < 0 ∨ (d:ℤ) < q-i
  · exact Double.eliminate_acyclic (P.outside i q he)
  let p := (q-i).toNat
  have hp : q-i = (p:ℤ) := by omega
  have hd : p ≤ d := by omega
  exact (P.sectionAt p hd).eliminate hp (vanish (d-p) (by omega) q (by omega))

end
end Commuting.Vanishing
