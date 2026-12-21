import Commuting.Vanishing.BaseChange

/-! Čech totalization commutes with the derived restriction to any
list of coordinates. The isomorphism is at the chain level. -/
namespace Commuting.Vanishing.Double
open CategoryTheory HomologicalComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] (D : Double R) (z : R)

def distribute (i : ℤ) : (D.step z).group i ≃ₗ[R] (D.group (i+1) × D.group i) where
  toFun x := (fun q => (D.split z q i (x q)).1,fun q => (D.split z q i (x q)).2)
  invFun y q := (D.split z q i).symm (y.1 q,y.2 q)
  left_inv x := funext fun q => (D.split z q i).symm_apply_apply (x q)
  right_inv y := Prod.ext
    (funext fun q => congrArg Prod.fst ((D.split z q i).apply_symm_apply (y.1 q,y.2 q)))
    (funext fun q => congrArg Prod.snd ((D.split z q i).apply_symm_apply (y.1 q,y.2 q)))
  map_add' x y := Prod.ext
    (funext fun q => congrArg Prod.fst (map_add (D.split z q i) (x q) (y q)))
    (funext fun q => congrArg Prod.snd (map_add (D.split z q i) (x q) (y q)))
  map_smul' r x := Prod.ext
    (funext fun q => congrArg Prod.fst (map_smul (D.split z q i) r (x q)))
    (funext fun q => congrArg Prod.snd (map_smul (D.split z q i) r (x q)))

def merge (i : ℤ) : (D.step z).total.X i ≃ₗ[R] (Koszul.step z D.total).X i :=
  (D.distribute z i).trans (Cone.split D.total z i).symm

theorem split_merge (i : ℤ) (x : (D.step z).group i) :
    Cone.split D.total z i (D.merge z i x) = D.distribute z i x :=
  (Cone.split D.total z i).apply_symm_apply _

theorem distribute_fst (i q : ℤ) (x : (D.step z).group i) :
    (D.distribute z i x).1 q = (D.split z q i (x q)).1 := rfl

theorem distribute_snd (i q : ℤ) (x : (D.step z).group i) :
    (D.distribute z i x).2 q = (D.split z q i (x q)).2 := rfl

theorem diff_step_fst (i : ℤ) (x : (D.step z).group i) :
    (D.distribute z (i+1) ((D.step z).diff i (i+1) x)).1 =
      -D.diff (i+1) (i+1+1) (D.distribute z i x).1 := by
  funext q
  rw [distribute_fst,diff_apply,map_add,Prod.fst_add]
  erw [Cone.fst_d (D.col q) z i (x q),horizontal_fst _ _ _ _ _ _ (x (q-1)),
    Pi.neg_apply,diff_apply,distribute_fst,distribute_fst,neg_add]

theorem diff_step_snd (i : ℤ) (x : (D.step z).group i) :
    (D.distribute z (i+1) ((D.step z).diff i (i+1) x)).2 =
      z • (D.distribute z i x).1 + D.diff i (i+1) (D.distribute z i x).2 := by
  funext q
  rw [distribute_snd,diff_apply,map_add,Prod.snd_add]
  erw [Cone.snd_d (D.col q) z i (x q),horizontal_snd _ _ _ _ _ _ (x (q-1)),
    Pi.add_apply,Pi.smul_apply,diff_apply,distribute_fst,distribute_snd,distribute_snd,add_assoc]

theorem merge_d (i : ℤ) (x : (D.step z).group i) :
    (Koszul.step z D.total).d i (i+1) (D.merge z i x) =
      D.merge z (i+1) ((D.step z).total.d i (i+1) x) := by
  apply (Cone.split D.total z (i+1)).injective
  rw [split_merge,total_d _ i _ rfl]
  apply Prod.ext
  · rw [Cone.fst_d,split_merge,D.total_d _ _ rfl]
    exact (D.diff_step_fst z i x).symm
  · rw [Cone.snd_d,split_merge,D.total_d _ _ rfl]
    exact (D.diff_step_snd z i x).symm

def stepIso : (D.step z).total ≅ Koszul.step z D.total :=
  Hom.isoOfComponents (fun i => (D.merge z i).toModuleIso) (by
    intro i j hij
    change i+1=j at hij
    subst j
    exact ModuleCat.hom_ext (LinearMap.ext (D.merge_d z i)))

def tensorIso : ∀ xs : List R, (D.tensor xs).total ≅ Koszul.tensor D.total xs
  | [] => Iso.refl _
  | x :: xs => (D.tensor xs).stepIso x ≪≫ Koszul.stepIso x (tensorIso xs)

end
end Commuting.Vanishing.Double
