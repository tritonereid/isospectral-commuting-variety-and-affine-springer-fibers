import Commuting.Vanishing.Cone

/-! Compute the top degree of the derived special fibre by induction
over an arbitrary list of coordinates. -/
namespace Commuting.Vanishing
open CategoryTheory CochainComplex HomologicalComplex Submodule
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (i : ℤ) (I : Ideal R)

def Exhausted : Prop := Z K i ≤ B K i ⊔ I • Z K i

def Above : Prop := ∀ j : ℤ, i < j → Limits.IsZero (K.homology j)

namespace Cone
variable (z : R)

theorem maps_cycles : (Z K i).map (right K z i) ≤ Z (T K z) i := by
  rintro _ ⟨x,hx,rfl⟩
  change K.d i (i+1) x = 0 at hx
  change (T K z).d _ _ _ = 0
  rw [d_right,hx,map_zero]

theorem maps_boundaries : (B K i).map (right K z i) ≤ B (T K z) i := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨right K z _ x,ConcreteCategory.congr_hom
    (mappingCone.inr_f_d (z • 𝟙 K) (i-1) i) x⟩

theorem above_step (h : Above K i) : Above (T K z) i := by
  intro j hj
  apply (exact_iff _ _).mpr
  refine (cycles_le K z j (h _ (by omega))).trans (sup_le le_rfl ?_)
  exact (map_mono ((exact_iff K j).mp (h j hj))).trans (maps_boundaries K j z)

theorem inverse_image (hz : z ∈ I) {x : K.X i} (h : right K z i x ∈ B (T K z) i) :
    x ∈ B K i ⊔ I • Z K i := by
  obtain ⟨y,hy⟩ := h
  change (T K z).d (i-1) i y = right K z i x at hy
  have hf := first_d K z i y
  rw [hy,first_right] at hf
  have hs := second_d K z i y
  rw [hy,second_right] at hs
  exact Submodule.mem_sup.mpr ⟨_,⟨second K z (i-1) y,rfl⟩,_,
    smul_mem_smul hz (neg_eq_zero.mp hf.symm),(add_comm _ _).trans hs.symm⟩

theorem descend (hz : z ∈ I) (h : Above K i) (hc : Exhausted (T K z) i I) :
    Exhausted K i I := by
  have he : Z (T K z) i ≤ B (T K z) i ⊔ (I • Z K i).map (right K z i) := by
    rw [map_smul'']
    refine hc.trans (sup_le le_sup_left (Submodule.smul_le.mpr ?_))
    intro r hr t ht
    obtain ⟨b,hb,a,ha,rfl⟩ := mem_sup.mp (cycles_le K z i (h _ (by omega)) ht)
    rw [smul_add]
    exact mem_sup.mpr ⟨_,(B _ _).smul_mem r hb,_,smul_mem_smul hr ha,rfl⟩
  intro x hx
  obtain ⟨b,hb,_,⟨y,hy,rfl⟩,heq⟩ := Submodule.mem_sup.mp
    (he (maps_cycles K i z (Submodule.mem_map_of_mem (f := right K z i) hx)))
  have hxy : right K z i (x-y) ∈ B (T K z) i := by
    have eq : right K z i (x-y) = b :=
      (map_sub _ x y).trans ((congrArg (· - right K z i y) heq.symm).trans
        (add_sub_cancel_right _ _))
    rwa [eq]
  rw [← sub_add_cancel x y]
  exact (B K i ⊔ I • Z K i).add_mem (inverse_image K i I z hz hxy)
    (mem_sup_right hy)

end Cone

theorem tensor_above (h : Above K i) (xs : List R) : Above (Koszul.tensor K xs) i := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Cone.above_step _ _ x ih

theorem descend (h : Above K i) (xs : List R) (hx : ∀ x ∈ xs, x ∈ I)
    (ht : Limits.IsZero ((Koszul.tensor K xs).homology i)) : Exhausted K i I := by
  suffices aux : ∀ ys : List R, (∀ x ∈ ys, x ∈ I) →
      Exhausted (Koszul.tensor K ys) i I → Exhausted K i I from
    aux xs hx (((exact_iff _ _).mp ht).trans le_sup_left)
  intro ys
  induction ys with
  | nil => exact fun _ e => e
  | cons z ys ih =>
    intro hz he
    exact ih (fun x ha => hz x (List.mem_cons_of_mem _ ha))
      (Cone.descend _ _ I z (hz z (List.mem_cons_self ..)) (tensor_above K i h ys) he)

end
end Commuting.Vanishing
