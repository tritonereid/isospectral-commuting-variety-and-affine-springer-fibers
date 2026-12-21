import Commuting.V2.Nerve
import Commuting.FormsV2.Assemble
import Commuting.GlobalDual.Dual

/-! At a zero of the section, evaluation in Čech degree zero kills
the differential of the entire total complex. -/
namespace Commuting.V2.Bundle
open Module GlobalDual Exterior
noncomputable section
universe u
variable {R k M : Type u} [CommRing R] [Field k] [AddCommGroup M] [Module k M]
    {S : Nerve k R} (B : Bundle S M) (p : S.P 0) {φ : R →+* k}
    (h : ∀ a, S.base 0 a p = φ a)

abbrev row (r : ℕ) (x : low B.total r) : ExteriorAlgebra k M :=
  (show B.double.part (-(r:ℤ)) from x).val 0 p

def readAt (r : ℕ) : low B.total r →ₛₗ[φ] ↥(⋀[k]^r M) where
  toFun x := ⟨B.row p r x,by
    have hx := ((show B.double.part (-(r:ℤ)) from x).property 0).2 p
    simp only [Nat.cast_zero,zero_sub,neg_neg,LayerV2.W_nat] at hx
    exact hx⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' a x := Subtype.ext (congrArg (· • B.row p r x) (h a))

theorem readAt_kills (hp : B.c p = 0) (r : ℕ) (x : low B.total (r+1)) :
    B.readAt p h r (GlobalDual.δ B.total r x) = 0 := by
  apply Subtype.ext
  change (show B.double.part (-(r:ℤ)) from B.total.d (-(↑(r+1):ℤ)) _ x).val 0 p =
    (0 : ExteriorAlgebra k M)
  rw [B.double.total_d_val (by omega)]
  change contraction (B.c p) (B.row p (r+1) x) +
    ((-(↑(r+1):ℤ)).negOnePow : ℤ) • (0 : ExteriorAlgebra k M) = 0
  rw [hp,smul_zero,add_zero,contraction,map_zero,LinearMap.zero_apply]

theorem readAt_chain {A : Type u} [CommRing A] {θ : A →+* R} {K : Koszul.Complex A}
    (a : B.double.Augmentation θ K) (r : ℕ) (x : K.X (-(r:ℤ))) :
    (B.readAt p h r (a.chain.f _ x)).val = a.form r x p :=
  congrArg (fun z : B.double.All => z 0 p) (a.chain_val r x)

end
end Commuting.V2.Bundle
