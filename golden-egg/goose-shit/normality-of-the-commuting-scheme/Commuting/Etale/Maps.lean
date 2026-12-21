import Commuting.Etale.Localization

/-! Functoriality of the inverse image of a principal open. -/
namespace Commuting.Torsor
open IsLocalization
noncomputable section
attribute [local instance] base
variable {R S T W : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Group W] (d : R) (f : S →ₐ[R] T)
    {σ : W →* (S ≃ₐ[R] S)} {τ : W →* (T ≃ₐ[R] T)}

theorem map_unit : IsUnit (((algebraMap T (Over T d)).comp f.toRingHom) (algebraMap R S d)) := by
  change IsUnit (algebraMap T (Over T d) (f (algebraMap R S d)))
  rw [f.commutes]
  exact Away.algebraMap_isUnit _

def overHom : Over S d →+* Over T d := Away.lift _ (map_unit d f)

theorem overHom_apply (z : S) :
    overHom d f (algebraMap S (Over S d) z) = algebraMap T (Over T d) (f z) :=
  Away.lift_eq _ (map_unit d f) z

theorem overHom_base :
    (overHom d f).comp (algebraMap (Localization.Away d) (Over S d)) =
      algebraMap (Localization.Away d) (Over T d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext a
  simp only [RingHom.comp_apply,base_apply,overHom_apply,f.commutes]

def overMap : Over S d →ₐ[Localization.Away d] Over T d where
  __ := overHom d f
  commutes' a := DFunLike.congr_fun (overHom_base d f) a

theorem overMap_apply (z : S) :
    overMap d f (algebraMap S (Over S d) z) = algebraMap T (Over T d) (f z) :=
  overHom_apply d f z

theorem overMap_action (hf : ∀ w x, τ w (f x) = f (σ w x)) (w : W) (x : Over S d) :
    localized d τ w (overMap d f x) = overMap d f (localized d σ w x) := by
  have he : (liftHom d τ w).comp (overHom d f) = (overHom d f).comp (liftHom d σ w) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S d))
    ext z
    simp only [RingHom.comp_apply,overHom_apply,lift_apply,hf]
  exact DFunLike.congr_fun he x

end
end Commuting.Torsor
