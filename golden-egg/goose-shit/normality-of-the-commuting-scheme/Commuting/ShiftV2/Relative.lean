import Commuting.ShiftV2.Normalize
import Commuting.ShiftV2.Signed
import Commuting.GlobalDual.BracketModel

/-! Signed Koszul duality over an arbitrary commutative ring.
The same construction applies to the global bracket and to each local chart. -/
namespace Commuting.ShiftV2
open CategoryTheory HomologicalComplex Module Exterior GlobalDual
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (B : Basis (Fin m) R M) (f : Dual R M)

abbrev localK := (complex f).extend ComplexShape.embeddingDownNat
abbrev LocalTerm (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (i : ℕ) :=
  ↥(⋀[R]^i M)

def localIso (n : ℕ) : (localK f).X (-(n:ℤ)) ≅ ModuleCat.of R (LocalTerm R M n) :=
  (complex f).extendXIso ComplexShape.embeddingDownNat (i := n) (by simp)

def insertLocal (n : ℕ) : LocalTerm R M n →ₗ[R] low (localK f) n := (localIso f n).inv.hom

theorem insert_comm (n : ℕ) (v : LocalTerm R M (n+1)) :
    δ (localK f) n (insertLocal f (n+1) v) = insertLocal f n (differential f n v) := by
  have he : (localIso f (n+1)).inv ≫ (localK f).d (-(↑(n+1) : ℤ)) (-↑n) =
      (complex f).d (n+1) n ≫ (localIso f n).inv := by
    rw [extend_d_eq _ _ (i := n+1) (j := n) (by simp) (by simp)]
    exact Iso.inv_hom_id_assoc _ _
  rw [show (complex f).d (n+1) n = delta f n from ChainComplex.of_d _ _ _ _] at he
  exact ConcreteCategory.congr_hom he v

set_option maxHeartbeats 750000

include B in
theorem outside (i : ℤ) (h : ¬ (-(m:ℤ) ≤ i ∧ i ≤ 0)) :
    Subsingleton ((localK f).X i) := by
  by_cases hi : 0 < i
  · apply ModuleCat.isZero_iff_subsingleton.mp
    apply isZero_extend_X
    intro n
    simp
    omega
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨(-i).toNat,by omega⟩
  have hz : (⋀[R]^n M) = ⊥ :=
    above_rank B (by rw [Fintype.card_fin]; omega)
  haveI : Subsingleton (LocalTerm R M n) := by
    unfold LocalTerm
    rw [hz]
    infer_instance
  exact (localIso f n).toLinearEquiv.injective.subsingleton

def piece (i j : ℕ) (h : i+j=m) : low (localK f) i ≃ₗ[R] Dual R (low (localK f) j) :=
  (localIso f i).toLinearEquiv.trans
    ((oriented (normalized B) h).trans (localIso f j).toLinearEquiv.dualMap)

theorem piece_apply (i j : ℕ) (h : i+j=m) (x : LocalTerm R M i) (y : LocalTerm R M j) :
    piece B f i j h (insertLocal f i x) (insertLocal f j y) = oriented (normalized B) h x y := by
  change oriented (normalized B) h
    ((localIso f i).toLinearEquiv ((localIso f i).toLinearEquiv.symm x))
    ((localIso f j).toLinearEquiv ((localIso f j).toLinearEquiv.symm y)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

private def bridge (i j : ℤ) (p q : ℕ) (hi : i = -(p:ℤ)) (hj : j = -(q:ℤ)) (h : p+q=m) :
    (localK f).X i ≃ₗ[R] Dual R ((localK f).X j) :=
  ((localK f).XIsoOfEq hi).toLinearEquiv.trans
    ((piece B f p q h).trans ((localK f).XIsoOfEq hj).toLinearEquiv.dualMap)

private theorem bridge_eq (i j p q : ℕ) (hi : -(i:ℤ) = -(p:ℤ)) (hj : -(j:ℤ) = -(q:ℤ)) (h : p+q=m) :
    bridge B f _ _ p q hi hj h = piece B f i j (by omega) := by
  obtain rfl : p=i := by omega
  obtain rfl : q=j := by omega
  exact LinearEquiv.ext fun x => LinearMap.ext fun y => rfl

def entry (i j : ℤ) (h : i+j= -(m:ℤ)) :
    (localK f).X i ≃ₗ[R] Dual R ((localK f).X j) :=
  if h' : -(m:ℤ) ≤ i ∧ i ≤ 0 then
    bridge B f i j (-i).toNat (-j).toNat (by omega) (by omega) (by omega)
  else
    letI := outside B f i h'
    letI := outside B f j (by omega)
    LinearEquiv.ofSubsingleton _ _

theorem entry_negative (i j : ℕ) (h : i+j=m) :
    entry B f (-(i:ℤ)) (-(j:ℤ)) (by omega) = piece B f i j h := by
  rw [entry,dif_pos (by omega)]
  exact bridge_eq B f i j _ _ _ _ _

theorem entry_comm (a b c d : ℤ) (h : a+d= -(m:ℤ)) (h' : b+c= -(m:ℤ)) (hab : a+1=b)
    (x : (localK f).X a) (y : (localK f).X c) :
    entry B f a d h x ((localK f).d c d y) = entry B f b c h' ((localK f).d a b x) y := by
  by_cases ha : -(m:ℤ) ≤ a ∧ a ≤ 0
  · by_cases hc : -(m:ℤ) ≤ c ∧ c ≤ 0
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, b = -(i:ℤ) := ⟨(-b).toNat,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, d = -(j:ℤ) := ⟨(-d).toNat,by omega⟩
      obtain rfl : a = -(↑(i+1):ℤ) := by omega
      obtain rfl : c = -(↑(j+1):ℤ) := by omega
      obtain ⟨u,rfl⟩ := (localIso f (i+1)).toLinearEquiv.symm.surjective x
      obtain ⟨v,rfl⟩ := (localIso f (j+1)).toLinearEquiv.symm.surjective y
      rw [entry_negative _ _ _ _ (by omega),entry_negative _ _ _ _ (by omega)]
      change piece B f (i+1) j _ (insertLocal f _ u) (δ (localK f) j (insertLocal f _ v)) =
        piece B f i (j+1) _ (δ (localK f) i (insertLocal f _ u)) (insertLocal f _ v)
      rw [insert_comm,insert_comm,piece_apply,piece_apply]
      exact oriented_comm B (normalized B) _ _ _ _
    haveI := outside B f c hc
    rw [show y = 0 from Subsingleton.elim _ _,map_zero,map_zero,map_zero]
  haveI := outside B f a ha
  rw [show x = 0 from Subsingleton.elim _ _,map_zero,LinearMap.zero_apply,map_zero,map_zero,
    LinearMap.zero_apply]

def scalarDual : localK f ≅ dual (localK f) m :=
  Hom.isoOfComponents
    (fun i => (entry B f i (index m i) (by rw [index_eq]; omega)).toModuleIso)
    (fun i j hij => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.ext fun y =>
      entry_comm B f i j (index m j) (index m i) _ _ hij x y))

/-- Dual with values in a line, without identifying that line with the ring. -/
def dualInto (Y : Koszul.Complex R) (d : ℕ) (T : Type u) [AddCommGroup T] [Module R T] :
    Koszul.Complex R where
  X i := ModuleCat.of R (Y.X (index d i) →ₗ[R] T)
  d i j := ModuleCat.ofHom (LinearMap.lcomp R T (Y.d (index d j) (index d i)).hom)
  shape i j h := by
    rw [Y.shape _ _ (by simp [index_eq] at h ⊢; omega)]
    exact ModuleCat.hom_ext (LinearMap.ext fun l => LinearMap.ext fun _ => map_zero l)
  d_comp_d' i j k _ _ :=
    ModuleCat.hom_ext (LinearMap.ext fun l => LinearMap.ext fun x => by
      change l (Y.d _ _ (Y.d _ _ x)) = 0
      rw [show Y.d _ _ (Y.d _ _ x) = 0 from
        ConcreteCategory.congr_hom (Y.d_comp_d (index d k) (index d j) (index d i)) x,map_zero])

/-- Undo the temporary trivialisation on the signed scalar pairing. -/
def detEntry (i j : ℤ) (h : i+j = -(m:ℤ)) :
    (localK f).X i ≃ₗ[R] ((localK f).X j →ₗ[R] LocalTerm R M m) :=
  (entry B f i j h).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R _) (normalized B).topLine.symm)

def pairDet : localK f ≅ dualInto (localK f) m (LocalTerm R M m) :=
  Hom.isoOfComponents
    (fun i => (detEntry B f i (index m i) (by rw [index_eq]; omega)).toModuleIso)
    (by
      intro i j hij
      refine ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
      exact congrArg (normalized B).topLine.symm (entry_comm B f i j (index m j) (index m i)
        (by rw [index_eq]; omega) (by rw [index_eq]; omega) hij x y))

theorem pairDet_apply (i j : ℕ) (h : i+j=m) (x : LocalTerm R M i) (y : LocalTerm R M j) :
    (detEntry B f (-(i:ℤ)) (-(j:ℤ)) (by omega) (insertLocal f i x) (insertLocal f j y)).val =
      (factor R i).val • (x.val*y.val) := by
  change ((normalized B).topLine.symm (entry B f _ _ _ (insertLocal f i x) (insertLocal f j y))).val = _
  rw [entry_negative _ _ _ _ h,piece_apply]
  change ((normalized B).perfectDet h ((factor R i).val • x) y).val = _
  rw [Volume.perfectDet_apply,Submodule.coe_smul_of_tower,smul_mul_assoc]

end
end Commuting.ShiftV2
