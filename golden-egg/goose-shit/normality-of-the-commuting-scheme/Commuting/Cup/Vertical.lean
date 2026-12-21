import Commuting.Cup.Unit

/-! Transport a spatial derivation identity to the Čech pairing. -/
namespace Commuting.Cup
open FibreModel Finset
noncomputable section
universe u v w
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    {P Q U P' Q' U' : Nerve.{u,v,w} R I}
    (f : P.Map P') (g : Q.Map Q') (h : U.Map U')
    (m : Pair P Q U) (l : Pair P' Q U') (r : Pair P Q' U') (a : R)

theorem face_map (x : P.Sections) (s t : Finset I) :
    onFace P' (fun u => f.leg u (x u)) s t = f.leg s (onFace P x s t) := by
  by_cases ht : t ⊆ s
  · rw [onFace,onFace,face_eq _ _ ht,face_eq _ _ ht,f.comm]
  rw [onFace,onFace,face,face,dif_neg ht,dif_neg ht,LinearMap.zero_apply,LinearMap.zero_apply,
    map_zero]

theorem derivation
    (rule : ∀ s x y, h.leg s (m.app s x y) =
      l.app s (f.leg s x) y + a • r.app s x (g.leg s y))
    (i j k : ℤ) (x : P.Cochains (i+1)) (y : Q.Cochains (j+1)) :
    h.cochains (k+1) (m.cup i j k x y) =
      l.cup i j k (f.cochains (i+1) x) y +
        a • r.cup i j k x (g.cochains (j+1) y) := by
  funext s
  have ex : P'.put _ (f.cochains (i+1) x) = fun t => f.leg t (P.put (i+1) x t) :=
    funext (fun t => (f.put_comm _ x t).symm)
  have ey : Q'.put _ (g.cochains (j+1) y) = fun t => g.leg t (Q.put (j+1) y t) :=
    funext (fun t => (g.put_comm _ y t).symm)
  change h.leg s.val (m.value (P.put _ x) (Q.put _ y) s.val) =
    l.value (P'.put _ (f.cochains _ x)) (Q.put _ y) s.val +
      a • r.value (P.put _ x) (Q'.put _ (g.cochains _ y)) s.val
  simp only [ex,ey,Pair.value,product,atCut,map_sum,rule,face_map,sum_add_distrib,smul_sum]

end
end Commuting.Cup
