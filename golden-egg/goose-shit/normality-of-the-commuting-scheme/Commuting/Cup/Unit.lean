import Commuting.Cup.Differential

/-! Two-sided units for ordered multiplication. The left identity
uses the first vertex and the right identity uses the last vertex. -/
namespace Commuting.Cup
open FibreModel Finset
noncomputable section
universe u v w w'
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    {P : Nerve.{u,v,w} R I} {Q : Nerve.{u,v,w'} R I}

def Compatible (P : Nerve.{u,v,w} R I) (e : P.Sections) :=
  ∀ s t (h : s ⊆ t), s.Nonempty → P.res s t h (e s) = e t

theorem vertex (e : P.Sections) (he : Compatible P e)
    {s t : Finset I} (h : t ⊆ s) (hc : t.card = 1) :
    onFace P (P.put 1 (P.take 1 e)) s t = e s := by
  rw [onFace,face_eq _ _ h,P.put_take _ _ (by omega),
    he t s h (card_pos.mp (by omega))]

theorem left (m : Pair P Q Q) (e : P.Sections) (he : Compatible P e)
    (hu : ∀ s, s.Nonempty → ∀ y, m.app s (e s) y = y)
    (q : ℤ) (hq : 0 ≤ q) (y : Q.Cochains (q+1)) :
    m.cup 0 q q (P.take 1 e) y = y := by
  funext s
  have hs := s.property
  have hn : s.val.Nonempty := card_pos.mp (by omega)
  let a := s.val.min' hn
  have ha : a ∈ s.val := min'_mem _ _
  have hb : back s.val a = s.val := filter_true_of_mem (fun i hi => min'_le s.val i hi)
  have hf := card_join s.val ha
  rw [hb] at hf
  change m.value (P.put 1 (P.take 1 e)) (Q.put _ y) s.val = y s
  rw [Pair.value,product,sum_eq_single_of_mem a ha]
  · rw [atCut,vertex e he (show front s.val a ⊆ s.val from filter_subset _ _) (by omega),
      hu _ hn,hb,onFace,face_self]
    exact congrFun (Q.take_put _ y) s
  intro i hi hne
  have hc : ((front s.val i).card:ℤ) ≠ 1 := by
    intro h
    have := card_join s.val hi
    have eq : back s.val i = s.val := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hm : a ∈ back s.val i := eq.symm ▸ ha
    exact hne (le_antisymm (mem_filter.mp hm).2 (min'_le s.val i hi))
  rw [atCut,onFace,face_zero P _ _ _ (P.put_off _ _ hc),map_zero,LinearMap.zero_apply]

theorem right (m : Pair Q P Q) (e : P.Sections) (he : Compatible P e)
    (hu : ∀ s, s.Nonempty → ∀ y, m.app s y (e s) = y)
    (q : ℤ) (hq : 0 ≤ q) (y : Q.Cochains (q+1)) :
    m.cup q 0 q y (P.take 1 e) = y := by
  funext s
  have hs := s.property
  have hn : s.val.Nonempty := card_pos.mp (by omega)
  let a := s.val.max' hn
  have ha : a ∈ s.val := max'_mem _ _
  have hf : front s.val a = s.val := filter_true_of_mem (fun i hi => le_max' s.val i hi)
  have hb := card_join s.val ha
  rw [hf] at hb
  change m.value (Q.put _ y) (P.put 1 (P.take 1 e)) s.val = y s
  rw [Pair.value,product,sum_eq_single_of_mem a ha]
  · rw [atCut,vertex e he (show back s.val a ⊆ s.val from filter_subset _ _) (by omega),
      hu _ hn,hf,onFace,face_self]
    exact congrFun (Q.take_put _ y) s
  intro i hi hne
  have hc : ((back s.val i).card:ℤ) ≠ 1 := by
    intro h
    have := card_join s.val hi
    have eq : front s.val i = s.val := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hm : a ∈ front s.val i := eq.symm ▸ ha
    exact hne (le_antisymm (le_max' s.val i hi) (mem_filter.mp hm).2)
  rw [atCut,onFace,onFace,face_zero P _ _ _ (P.put_off _ _ hc),map_zero]

end
end Commuting.Cup
