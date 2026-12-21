import Commuting.Etale.Apply
import Commuting.Etale.Free
import Commuting.Inner.Theorem

/-! On either chart of U the actual projection of the isospectral
variety, as well as its normalization, is a finite étale W-torsor. -/
namespace Commuting.Regular
open LieAlgebra Module Flag Torsor
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) (c : A.FixesCenter) (b : Bool)

attribute [local instance] OrbitData.projectedAlgebra Paper.viaPullback base
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000

abbrev image (A : Adjoint k L G) := Over ((orbit H A).imageRing e) (atChart e b)
abbrev norm (A : Adjoint k L G) := Over ((orbit H A).normalized e) (atChart e b)
abbrev imageAction (A : Adjoint k L G) :=
  localized (atChart e b) ((orbit H A).weyl e (action H A))
abbrev normAction :=
  letI := (orbit H A).image_domain e (U.action (Reductive.diagonal H))
  localized (atChart e b) (Paper.weyl e (orbit H A) (action H A))

include U E c in
theorem cover : Cover (imageAction H e b A) := by
  let D := Reductive.diagonal H
  let P := orbit H A
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  letI := (normal e b).1
  letI := (normal e b).2
  exact P.cover e (action H A) _ (free U E H e c b) (Paper.restriction e U E c)
    (Richardson.density e H U E)

include E c in
theorem norm_cover : Cover (normAction U H e b) := by
  let D := Reductive.diagonal H
  let P := orbit H A
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  letI := (normal e b).1
  letI := (normal e b).2
  exact P.cover_norm e (action H A) _ (free U E H e c b) (Paper.restriction e U E c)
    (Richardson.density e H U E)

include U E c in
theorem etale :
    Module.Finite (chart e b) (image H e b A) ∧ Algebra.Etale (chart e b) (image H e b A) ∧
      Module.Projective (chart e b) (image H e b A) := by
  letI := Adjoint.finite_center H (Reductive.diagonal H) (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact (cover U E H e c b).finite_etale

include U E c in
theorem norm_etale :
    Module.Finite (chart e b) (norm H e b A) ∧ Algebra.Etale (chart e b) (norm H e b A) ∧
      Module.Projective (chart e b) (norm H e b A) := by
  letI := Adjoint.finite_center H (Reductive.diagonal H) (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact (norm_cover U E H e c b).finite_etale

end
end Commuting.Regular
