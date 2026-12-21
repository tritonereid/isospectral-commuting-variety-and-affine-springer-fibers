import Commuting.Smooth.Variables
import Commuting.Smooth.Kernel

/-! Project one element onto the centralizer of the other. The
retraction is natural over any base on which the discriminant is a unit. -/
namespace Commuting.Regular
open Module MvPolynomial Richardson Matrix LieAlgebra
noncomputable section
variable {k L ι R S : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S]

def adjust (x y : ι → R) (u : R) := u • (atCoord x (Q e) *ᵥ y)

theorem adjusted (x y : ι → R) (u : R) : br e x (adjust e x y u) = 0 :=
  (split e x u y).property

omit [CharZero k] [HasCentralRadical k L] in
theorem natural (x y : ι → R) (f : R →ₐ[k] S) (u : R) :
    f ∘ adjust e x y u = adjust e (f ∘ x) (f ∘ y) (f u) := by
  unfold adjust
  rw [← atCoord_natural]
  ext i
  exact map_mul _ _ _

theorem adjust_eq (x y : ι → R) (u : R) (hu : u * aeval x (disc e) = 1)
    (hy : br e x y = 0) : adjust e x y u = y :=
  congrArg Subtype.val (split_left e x u hu ⟨y,hy⟩)

def π := Ideal.Quotient.mkₐ k (bracketIdeal e)

def denom (b : Bool) := baseMap k ι b (disc e)

omit [CharZero k] [IsAlgClosed k] [HasCentralRadical k L] in
theorem denom_eval (b : Bool) (g : Ambient ι k →ₐ[k] R) :
    g (denom e b) = aeval (arg b g) (disc e) := DFunLike.congr_fun (base_comp b g) _

theorem adjust_lift (b : Bool) (f : R →ₐ[k] S) (g : Ambient ι k →ₐ[k] R)
    (h : Coord e →ₐ[k] S) (he : f.comp g = h.comp (π e))
    (hd : IsUnit (g (denom e b))) :
    ∃ s : Coord e →ₐ[k] R, s (π e (denom e b)) = g (denom e b) ∧ f.comp s = h := by
  obtain ⟨u,hu⟩ := hd.exists_left_inv
  let x := arg b g
  let y := arg (!b) g
  let p := pair (k := k) b x (adjust e x y u)
  have hp : bracketIdeal e ≤ RingHom.ker p := by
    rw [relation e b]
    unfold p
    rw [arg_left,arg_right,adjusted]
  let s := Ideal.Quotient.liftₐ (bracketIdeal e) p fun _ ha => hp ha
  have sp : s.comp (π e) = p := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨s,?_,?_⟩
  · change (s.comp (π e)) (denom e b) = _
    rw [sp,denom_eval,denom_eval]
    unfold p
    rw [arg_left]
  have hy : br e (f ∘ x) (f ∘ y) = 0 := by
    apply (relation e b (f.comp g)).mp
    rw [he]
    intro a ha
    rw [RingHom.mem_ker,AlgHom.comp_apply,show π e a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      map_zero]
  have hu' : f u * aeval (f ∘ x) (disc e) = 1 := by
    change f u * aeval (arg b (f.comp g)) (disc e) = 1
    rw [← denom_eval,AlgHom.comp_apply,← map_mul,hu,map_one]
  have eq : f.comp p = f.comp g := by
    apply determined b
    · rw [arg_comp,arg_comp]
      unfold p
      rw [arg_left]
    · rw [arg_comp,arg_comp]
      unfold p
      rw [arg_right,natural,adjust_eq e _ _ _ hu' hy]
  apply AlgHom.ext
  intro a
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (bracketIdeal e) a
  exact DFunLike.congr_fun (show (f.comp s).comp (π e) = h.comp (π e) by
    rw [AlgHom.comp_assoc,sp,eq,he]) z

end
end Commuting.Regular
