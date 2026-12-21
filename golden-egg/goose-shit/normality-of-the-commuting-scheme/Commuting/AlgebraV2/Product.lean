import Commuting.FibreModel.Action

/-! Over the full marked ring both zeroth cohomology modules are
generically cyclic. Consequently it suffices to check preservation of the
unit: multiplicativity follows even for products specified independently
on the two complexes. -/
namespace Commuting.FibreModel.DescentData
noncomputable section
universe u v w z
variable {R : Type u} {S : Type v} {M : Type w} {N : Type z}
    [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {φ : R →+* S} {d : R}
    (D : DescentData φ N d) (f : M ≃ₗ[R] N)

def source : DescentData φ M d where
  generator := {
    regular := (f.isSMulRegular_congr d).mpr D.generator.regular
    val := f.symm D.generator.val
    spans := by
      intro x
      obtain ⟨n,r,he⟩ := D.generator.spans (f x)
      exact ⟨n,r,f.injective (by rw [map_smul,map_smul,f.apply_symm_apply,he])⟩ }
  onto := D.onto
  ann r hr x := f.injective (by rw [map_smul,map_zero,D.ann _ hr])
  nontrivial := by
    letI := D.nontrivial
    exact f.symm.injective.nontrivial

variable (m : Product R M) (n : Product R N) (one : f m.unit = n.unit)

include one D in
theorem preserves (x y : M) : f (m.mul x y) = n.mul (f x) (f y) := by
  let V := (D.source f).generator
  obtain ⟨t,r,hr⟩ := V.spans m.unit
  have hr' : d^t • n.unit = r • f V.val := by rw [← one,← map_smul,hr,map_smul]
  have aux (v w : N) (h : r • v = r • w) : v = w := by
    apply D.generator.regular.pow t
    change d^t • v = d^t • w
    rw [← n.right v,← n.right w,← map_smul,← map_smul,hr',map_smul,map_smul,
      ← LinearMap.smul_apply r (n.mul v),← LinearMap.smul_apply r (n.mul w),
      ← map_smul n.mul,← map_smul n.mul,h]
  obtain ⟨l,s,hy⟩ := V.spans y
  have he : r • d^l • y = (s*d^t) • m.unit := by rw [hy,mul_smul,hr,smul_comm]
  apply D.generator.regular.pow l
  apply aux
  change r • d^l • f (m.mul x y) = r • d^l • n.mul (f x) (f y)
  rw [← map_smul,← map_smul,← map_smul,← map_smul,he,map_smul,m.right,map_smul,
    ← map_smul (n.mul (f x)),← map_smul (n.mul (f x)),
    ← map_smul f (d^l) y,← map_smul f r _,he,map_smul,one,map_smul,n.right]

def algEquiv :
    letI := (D.source f).ring m
    letI := (D.source f).algebra m
    letI := D.ring n
    letI := D.algebra n
    M ≃ₐ[S] N := by
  letI := (D.source f).ring m
  letI := (D.source f).algebra m
  letI := D.ring n
  letI := D.algebra n
  exact {
    __ := f.toAddEquiv
    map_mul' := D.preserves f m n one
    commutes' := by
      intro s
      obtain ⟨r,rfl⟩ := D.onto s
      change f ((D.source f).descend m (φ r)) = D.descend n (φ r)
      rw [(D.source f).descend_φ,D.descend_φ]
      change f (r • m.unit) = r • n.unit
      rw [map_smul,one] }

end
end Commuting.FibreModel.DescentData
