import Commuting.Connection.Pair
import Mathlib.LinearAlgebra.Lagrange

/-! A differential trace lemma for arbitrary commuting operators.
Simultaneous eigenlines suffice, with no diagonalizability requirement. -/
namespace Commuting.Connection
open Module LinearMap
noncomputable section
universe u v w
variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K]
    {δ : Derivation k K K} [IsAlgClosed K]

theorem diagonal (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Connection δ V) (f g : Module.End K V) (h : Commute f g) :
    ∃ (n : ℕ) (x y : Fin n → K),
      (∀ j : ℕ, trace K V (f^j * D.derivative f) = ∑ i, x i ^ j * δ (x i)) ∧
      trace K V (g * D.derivative f) = ∑ i, y i * δ (x i) := by
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    refine ⟨0,0,0,?_⟩
    have he : D.derivative f = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    simp [he]
  | inr hn =>
    obtain ⟨b,a,c,hf,hg⟩ := common f g h
    obtain ⟨n,x,y,hx,hy⟩ := diagonal b.W (b.next D) _ _ (b.commute hf hg h)
    refine ⟨n+1,Fin.cons a x,Fin.cons c y,?_,?_⟩
    · intro j
      rw [b.step D hf (b.power hf j) ((Commute.refl f).pow_right j),b.lower_pow hf,hx,
        Fin.sum_univ_succ]
      simp
    · rw [b.step D hf hg h,hy,Fin.sum_univ_succ]
      simp
termination_by finrank K V
decreasing_by exact b.drop

omit [IsAlgClosed K] in
theorem moments [CharZero K] {n : ℕ} (x : Fin n → K)
    (h : ∀ j : ℕ, (∑ i, x i ^ j * δ (x i)) = 0) (j : Fin n) : δ (x j) = 0 := by
  classical
  have all (p : Polynomial K) : (∑ i, p.eval (x i) * δ (x i)) = 0 := by
    induction p using Polynomial.induction_on' with
    | monomial m r =>
      simp only [Polynomial.eval_monomial,mul_assoc,← Finset.mul_sum,h,mul_zero]
    | add p q hp hq =>
      simp only [Polynomial.eval_add,add_mul,Finset.sum_add_distrib,hp,hq,zero_add]
  let s := Finset.univ.image x
  have mem (i) : x i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let p := Lagrange.basis s id (x j)
  have he (i) : p.eval (x i) * δ (x i) = if x j = x i then δ (x j) else 0 := by
    split
    · next h =>
      rw [← h,show p.eval (x j) = 1 from
        Lagrange.eval_basis_self (v := _root_.id) (Set.injOn_id _) (mem j),one_mul]
    · next h =>
      rw [show p.eval (x i) = 0 from Lagrange.eval_basis_of_ne (v := _root_.id) h (mem i),zero_mul]
  have hz := all p
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hz
  have hp : 0 < (Finset.univ.filter (fun i => x j = x i)).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hp.ne')

theorem trace_test [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D : Connection δ V) (f g : Module.End K V) (h : Commute f g)
    (hz : ∀ j : ℕ, trace K V (f^j * D.derivative f) = 0) :
    trace K V (g * D.derivative f) = 0 := by
  obtain ⟨n,x,y,hx,hy⟩ := diagonal V D f g h
  have he := moments (δ := δ) x (fun j => (hx j).symm.trans (hz j))
  rw [hy]
  exact Finset.sum_eq_zero fun i _ => by rw [he,mul_zero]

end
end Commuting.Connection
