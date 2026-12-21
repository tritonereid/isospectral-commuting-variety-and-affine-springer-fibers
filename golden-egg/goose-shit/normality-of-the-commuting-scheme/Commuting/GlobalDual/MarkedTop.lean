import Commuting.GlobalDual.Descent

/-! Transport through arbitrary projective replacements of both
complexes. Adjointness need only be checked on H⁰ of the resolution
of the nilradical complex. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex DerivedCategory Ginzburg.Parameter
noncomputable section
universe u v
variable {A : Type u} [CommRing A] {X Y N : Koszul.Complex A}

theorem kproj (hp : Perfect X)
    (hb : ∃ m : ℕ, ∀ i ≥ m, Subsingleton (X.X (i:ℤ))) : KProj X := by
  obtain ⟨m,hm⟩ := hb
  refine ⟨hp.projective,m,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat,by omega⟩
  exact hm n (by omega)

variable {c d : ℕ} {F : FlagFiltration N} (L : Layers F)
    (x : X ⟶ N) [QuasiIso x] (hx : KProj X)
    (y : Y ⟶ F.J 0) [QuasiIso y] (hy : KProj Y)
    (P : X ⟶ dual X c) [QuasiIso P]
    (h : Positive (dual X c)) (he : c + F.rank = d)
    {T : Type u} [CommRing T] [Algebra A T] {t : T}
    (J : N.homology 0 ≃ₗ[A] T)

attribute [local instance] HasDerivedCategory.standard

def comparison : T ≃ₗ[A] Dzero Y d :=
  (dualIdentification P ((isoOfQuasiIsoAt x 0).toLinearEquiv.trans J)).trans
    (L.restrictTop x hx y hy h he).symm

theorem comparison_acts {a : Y ⟶ Y} {b : F.J 0 ⟶ F.J 0} {v : N ⟶ N}
    (ha : Homotopy (a ≫ y) (y ≫ b)) (hb : L.Preserves v b)
    (hm : Multiplies J v t) (had : ∀ u : X ⟶ X, Homotopy (u ≫ x) (x ≫ v) → Adjoint P u) :
    Acts (comparison L x hx y hy P h he J) a t := by
  obtain ⟨u,⟨hu⟩⟩ := lift_homotopy hx.projective hx.bounded x (x ≫ v)
  apply L.acts v b x hx y hy h he _ _ hu ha hb
  exact adjoint_acts P _ (hm.replace (fun _ => rfl) hu) (had u hu)

end
end Commuting.GlobalDual
