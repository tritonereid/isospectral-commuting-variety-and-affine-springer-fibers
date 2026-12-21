import Commuting.Normal
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.FinitePresentation

/-! Smoothness and normality of a principal open obtained as an
algebraic retract of a smooth normal principal open. -/
namespace Commuting.Regular
open Algebra IsLocalization
noncomputable section
universe u
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem formallySmooth_retract [FormallySmooth k B] (p : B →ₐ[k] A) (i : A →ₐ[k] B)
    (inv : ∀ a, p (i a) = a) : FormallySmooth k A where
  comp_surjective {R} _ _ J hj f := by
    obtain ⟨g,hg⟩ := FormallySmooth.comp_surjective J hj (f.comp p)
    refine ⟨g.comp i,AlgHom.ext fun a => ?_⟩
    exact (DFunLike.congr_fun hg (i a)).trans (congrArg f (inv a))

theorem smooth_retract [Smooth k B] (p : B →ₐ[k] A) (i : A →ₐ[k] B)
    (inv : ∀ a, p (i a) = a) : Smooth k A :=
  ⟨formallySmooth_retract p i inv,FinitePresentation.of_finiteType.mp
    (FiniteType.of_surjective p (fun a => ⟨i a,inv a⟩))⟩

theorem normal_retract [IsDomain B] [IsIntegrallyClosed B] (p : B →ₐ[k] A) (i : A →ₐ[k] B)
    (inv : ∀ a, p (i a) = a) : IsDomain A ∧ IsIntegrallyClosed A := by
  letI := i.toRingHom.toAlgebra
  let q : B →ₗ[A] A := {
    toFun := p
    map_add' := map_add p
    map_smul' a x := by
      change p (i a * x) = a * p x
      rw [map_mul,inv] }
  exact normal_of_retract q inv

def loc (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] (u : R) :=
  IsScalarTower.toAlgHom k R (Localization.Away u)

theorem loc_unit (u : A) : IsUnit (loc k u u) := Away.algebraMap_isUnit u

def extend (u : A) (i : A →ₐ[k] B) (hi : IsUnit (i u)) : Localization.Away u →ₐ[k] B where
  __ := Away.lift u (g := i.toRingHom) hi
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k A (Localization.Away u)]
    exact (Away.lift_eq u (g := i.toRingHom) hi _).trans (i.commutes _)

theorem extend_loc (u : A) (i : A →ₐ[k] B) (hi : IsUnit (i u)) (a : A) :
    extend u i hi (loc k u a) = i a :=
  Away.lift_eq u (g := i.toRingHom) hi a

theorem loc_ext {u : A} {p q : Localization.Away u →ₐ[k] B}
    (h : ∀ a, p (loc k u a) = q (loc k u a)) : p = q :=
  AlgHom.ext (fun x => DFunLike.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers u) (j := p.toRingHom)
      (k := q.toRingHom) (RingHom.ext h)) x)

def localize (f : B →ₐ[k] A) (u : B) : Localization.Away u →ₐ[k] Localization.Away (f u) :=
  extend u ((loc k (f u)).comp f) (loc_unit (k := k) (f u))

theorem localize_loc (f : B →ₐ[k] A) (u b : B) :
    localize f u (loc k u b) = loc k (f u) (f b) :=
  extend_loc u ((loc k (f u)).comp f) (loc_unit (k := k) (f u)) b

theorem split_local (f : B →ₐ[k] A) (u : B) (s : A →ₐ[k] Localization.Away u)
    (hu : s (f u) = loc k u u) (hs : ∀ a, localize f u (s a) = loc k (f u) a) :
    ∃ i : Localization.Away (f u) →ₐ[k] Localization.Away u,
      ∀ a, localize f u (i a) = a := by
  let i := extend (f u) s (by rw [hu]; exact loc_unit _)
  have h : (localize f u).comp i = AlgHom.id k _ := by
    apply loc_ext
    intro a
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    exact (congrArg (localize f u) (extend_loc _ _ _ _)).trans (hs a)
  exact ⟨i,DFunLike.congr_fun h⟩

end
end Commuting.Regular
