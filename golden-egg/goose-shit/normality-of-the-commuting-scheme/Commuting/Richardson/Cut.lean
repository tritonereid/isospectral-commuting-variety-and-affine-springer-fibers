import Commuting.Richardson.Height
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A linear relation among equations at a point saves a generator near
the point. We need only its consequence for primes contained in the point. -/
namespace Commuting.Richardson
open Module
noncomputable section

section Algebra
variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι]
    (g : ι → R)

def combo : (ι → K) →ₗ[K] R where
  toFun x := ∑ i, x i • g i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

theorem combo_single [DecidableEq ι] (i : ι) :
    combo g (Pi.single i (1:K)) = g i := by simp [combo,Pi.single_apply,ite_smul]

theorem combo_mem (J : Ideal R) (hg : ∀ i, g i ∈ J) (v : ι → K) :
    combo g v ∈ J :=
  J.sum_mem fun i _ => by rw [Algebra.smul_def]; exact J.mul_mem_left _ (hg i)

theorem span_mem {S : Set (ι → K)} {J : Ideal R} (h : ∀ v ∈ S, combo g v ∈ J)
    {v : ι → K} (hv : v ∈ Submodule.span K S) : combo g v ∈ J := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => rw [map_zero]; exact J.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
  | smul r x _ hx => rw [map_smul,Algebra.smul_def]; exact J.mul_mem_left _ hx

variable (m : Ideal R) [IsNoetherianRing R]

theorem nakayama {q J : Ideal R} (hq : q.IsPrime) (hle : q ≤ m) (hm : m ≠ ⊤)
    (h : J ≤ q ⊔ m*J) : J ≤ q := by
  obtain ⟨r,hr,hrJ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := m) (N := q) (N' := J) (IsNoetherian.noetherian J) le_rfl h
  have hne : r ∉ q := fun e => hm ((Ideal.eq_top_iff_one _).mpr (by
    simpa using m.sub_mem (hle e) hr))
  intro x hx
  exact (hq.mem_or_mem (hrJ (Submodule.smul_mem_pointwise_smul x r J hx))).resolve_left hne

theorem cut (hm : m ≠ ⊤) (S : Submodule K (ι → K)) (hg : ∀ i, g i ∈ m) :
    ∃ n : ℕ, n + finrank K S = Fintype.card ι ∧ ∃ f : Fin n → R, (∀ i, f i ∈ m) ∧
      ∀ q : Ideal R, q.IsPrime → q ≤ m → (∀ i, f i ∈ q) →
        (∀ v ∈ S, combo g v ∈ q ⊔ m * Ideal.span (Set.range g)) →
        ∀ i, g i ∈ q := by
  classical
  obtain ⟨T,hT⟩ := Submodule.exists_isCompl S
  let b := finBasis K T
  refine ⟨finrank K T,by simpa using Submodule.finrank_add_eq_of_isCompl hT.symm,
    fun i => combo g (b i : ι → K),fun _ => combo_mem g m hg _,?_⟩
  intro q hq hqm hf hv
  suffices h : Ideal.span (Set.range g) ≤ q from fun i => h (Ideal.subset_span (Set.mem_range_self i))
  apply nakayama m hq hqm hm
  rw [Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  have he : Pi.single i (1:K) ∈ S ⊔ T := by rw [hT.sup_eq_top]; trivial
  obtain ⟨u,hu,v,hv',he⟩ := Submodule.mem_sup.mp he
  rw [← combo_single (K := K) g i,← he,map_add]
  apply Submodule.add_mem _ (hv u hu)
  apply Submodule.mem_sup_left
  let z : T := ⟨v,hv'⟩
  have hz : v = ∑ j, (b.repr z j) • (b j : ι → K) := by
    simpa only [map_sum,map_smul] using (congrArg T.subtype (b.sum_repr z)).symm
  rw [hz,map_sum]
  exact q.sum_mem fun j _ => by rw [map_smul,Algebra.smul_def]; exact q.mul_mem_left _ (hf j)
end Algebra
end
end Commuting.Richardson
