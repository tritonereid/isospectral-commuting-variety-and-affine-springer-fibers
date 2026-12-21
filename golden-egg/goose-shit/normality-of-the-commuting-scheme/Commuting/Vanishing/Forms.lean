import Commuting.Vanishing.Eliminate

/-! A concrete first-page comparison. The vertical complexes on
Čech intersections can be split in different ways. We need only
the naturality of the projection on vertical cycles. -/
namespace Commuting.Vanishing
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

namespace Double
variable (D : Double R) (p : ℤ) (H : Koszul.Complex R)

/-- Identifying the vertical cohomology in degree -p with the
terms of the complex H, compatibly with the Čech maps. -/
structure Row where
  π : ∀ i q : ℤ, q-i=p → Z (D.col q) i →ₗ[R] H.X q
  onto : ∀ i q e, Function.Surjective (π i q e)
  kernel : ∀ i q e x, π i q e x = 0 ↔ x.val ∈ B (D.col q) i
  natural : ∀ i j q r (hi : i+1=j) (hq : q+1=r) (e : q-i=p) (x : Z (D.col q) i),
    π j r (by omega) (D.onCycles i j q r hi hq x) = H.d q r (π i q e x)

variable {D p H}
theorem Row.eliminate (P : Row D p H) {i q : ℤ} (e : q-i=p)
    (zero : Limits.IsZero (H.homology q)) : D.Eliminate i q := by
  intro x hx hh
  let y : Z (D.col q) i := ⟨x,hx⟩
  have hz : H.d q (q+1) (P.π i q e y) = 0 := by
    rw [← P.natural i (i+1) q (q+1) rfl rfl e,P.kernel]
    exact hh
  obtain ⟨u,hu⟩ := (exact_iff H q).mp zero hz
  change H.d (q-1) q u = P.π i q e y at hu
  have e' : q-1-(i-1)=p := by omega
  obtain ⟨a,rfl⟩ := P.onto (i-1) (q-1) e' u
  let v := D.onCycles (i-1) i (q-1) q (by omega) (by omega) a
  have hv : P.π i q e (y-v) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (P.natural _ i _ q (by omega) (by omega) e' a).trans hu |>.symm
  obtain ⟨b,hb⟩ := (P.kernel _ _ _ _).mp hv
  exact ⟨a,b,eq_sub_iff_add_eq.mp hb⟩

theorem eliminate_acyclic {i q : ℤ} (z : Limits.IsZero ((D.col q).homology i)) :
    D.Eliminate i q := by
  intro x hx _
  obtain ⟨v,hv⟩ := (exact_iff _ _).mp z hx
  exact ⟨0,v,(by rw [Submodule.coe_zero,map_zero,add_zero]; exact hv)⟩

end Double

/-- Ω r is a Čech complex for forms of degree r on a space of
dimension d. In applications its degree d-p term can also be
described as the pth exterior power of the tangent bundle. -/
def Nakano (d : ℕ) (Ω : ℕ → Koszul.Complex R) : Prop :=
  ∀ r : ℕ, r ≤ d → ∀ q : ℤ, (d:ℤ) < q + r → Limits.IsZero ((Ω r).homology q)

/-- After restriction to the second origin, the local Koszul
homology is concentrated in degrees -d to 0. On each of these rows
the projection identifies it with a complex of differential forms. -/
structure Forms (D : Double R) (d : ℕ) (Ω : ℕ → Koszul.Complex R) where
  bound : ℤ
  cover : D.FiniteCover bound
  outside : ∀ i q : ℤ, q-i < 0 ∨ (d:ℤ) < q-i → Limits.IsZero ((D.col q).homology i)
  row : ∀ p : ℕ, p ≤ d → D.Row p (Ω (d-p))

theorem Forms.positive {D : Double R} {d : ℕ} {Ω : ℕ → Koszul.Complex R}
    (P : Forms D d Ω) (vanish : Nakano d Ω) : Positive D.total := by
  apply D.positive P.bound P.cover
  intro i hi q
  by_cases he : q-i < 0 ∨ (d:ℤ) < q-i
  · exact Double.eliminate_acyclic (P.outside i q he)
  let p := (q-i).toNat
  have hp : q-i = (p:ℤ) := by omega
  have hd : p ≤ d := by omega
  exact (P.row p hd).eliminate hp (vanish (d-p) (by omega) q (by omega))

end
end Commuting.Vanishing
