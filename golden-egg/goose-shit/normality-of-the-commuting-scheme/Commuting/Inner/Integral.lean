import Commuting.Inner.Closure

/-! Irreducibility by polynomial paths. If f h is identically zero then
f times every elementary translate of h is identically zero, by restricting
to a line. Iteration yields the claim on the whole group. -/
namespace Commuting.Inner
open LieAlgebra Flag Polynomial
noncomputable section
variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    (x : L) (hx : IsNilpotent (ad k L x))

def path (t : k) : Aut k L := step (t • x) (scaled_nil x hx t)

theorem path_zero : path x hx 0 = 1 := by
  unfold path
  simp only [zero_smul,step_zero]

theorem path_one : path x hx 1 = step x hx := by
  unfold path
  simp only [one_smul]

theorem path_inv (t : k) :
    (path x hx t)⁻¹ = path (-x) (by rw [LieHom.map_neg]; exact hx.neg) t := by
  unfold path
  rw [step_inv]
  simp only [smul_neg]

variable {f h : Aut k L → k} (hf : f ∈ regular k L) (hh : h ∈ regular k L)

include hf in
theorem polynomial : ∃ p : k[X], ∀ t, p.eval t = f (path x hx t) := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,y,l⟩,rfl⟩ := hz
    cases b
    · obtain ⟨n,hn⟩ := hx
      exact ⟨_,expLine_eval x y l hn⟩
    · obtain ⟨n,hn⟩ := (show IsNilpotent (ad k L (-x)) by rw [LieHom.map_neg]; exact hx.neg)
      refine ⟨expLine (-x) y l n,fun t => ?_⟩
      change _ = l (((path x hx t)⁻¹).act y)
      rw [path_inv,expLine_eval _ _ _ hn]; rfl
  | algebraMap c => exact ⟨C c,fun _ => eval_C⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq]; rfl⟩
  | mul _ _ _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]; rfl⟩

def disjoint (f h : Aut k L → k) := ∀ g ∈ generated k L, f g * h g = 0

include hf hh in
theorem move_step (hz : disjoint f h) : disjoint f (fun g => h (g * step x hx)) := by
  intro a ha
  obtain ⟨p,hp⟩ := polynomial x hx (translate_left hf a)
  obtain ⟨q,hq⟩ := polynomial x hx (translate_left hh a)
  have he : p*q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,hp,hq,eval_zero]
    exact hz _ ((generated k L).mul_mem ha (step_mem _ _))
  have hp' := hp 0
  have hq' := hq 1
  rw [path_zero,mul_one] at hp'
  rw [path_one] at hq'
  change f a * h (a * step x hx) = 0
  rw [← hp',← hq']
  rcases mul_eq_zero.mp he with rfl|rfl <;> simp

include hf hh in
theorem move (hz : disjoint f h) {g : Aut k L} (hg : g ∈ generated k L) :
    disjoint f (fun a => h (a*g)) := by
  induction hg using Subgroup.closure_induction_left with
  | one => simpa using hz
  | mul_left a ha b _ ih =>
    obtain ⟨x,hx,rfl⟩ := ha
    simpa only [mul_assoc] using move_step x hx hf (translate_right hh b) ih
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨x,hx,rfl⟩ := ha
    rw [step_inv]
    simpa only [mul_assoc] using
      move_step (-x) (by rw [LieHom.map_neg]; exact hx.neg) hf (translate_right hh b) ih

variable (k L)
abbrev adjoint := envelope (generated k L)

theorem integral : IsDomain (functions (action (adjoint k L))) := by
  haveI : NoZeroDivisors (functions (action (adjoint k L))) := by
    constructor
    intro p q hpq
    obtain ⟨f,hf,ep⟩ := extends_regular _ p
    obtain ⟨h,hh,eq⟩ := extends_regular _ q
    have hz : disjoint f h := by
      intro g hg
      let g' : adjoint k L := ⟨g,le_envelope _ hg⟩
      rw [show f g = _ from ep g',show h g = _ from eq g']
      exact congrArg (ev _ g') hpq
    by_cases h0 : ∀ g ∈ generated k L, f g = 0
    · exact Or.inl (Subtype.ext (funext fun g => (ep g).symm.trans (g.property _ hf h0)))
    push Not at h0
    obtain ⟨g,hg,hne⟩ := h0
    have h1 : ∀ a ∈ generated k L, h a = 0 := by
      intro a ha
      have m := move hf hh hz ((generated k L).mul_mem ((generated k L).inv_mem hg) ha) g hg
      simp only [mul_inv_cancel_left] at m
      exact (mul_eq_zero.mp m).resolve_left hne
    exact Or.inr (Subtype.ext (funext fun a => (eq a).symm.trans (a.property _ hh h1)))
  exact NoZeroDivisors.to_isDomain _
end
end Commuting.Inner
