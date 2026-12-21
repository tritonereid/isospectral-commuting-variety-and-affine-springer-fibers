import Commuting.ExteriorLine

namespace Commuting.Exterior
open ExteriorAlgebra
noncomputable section
universe u

/-- The top coefficient of an exterior algebra in a choice of volume.
Its multiplication pairing represents every functional uniquely. -/
structure Volume (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) where
  out : Module.Dual R (ExteriorAlgebra R M)
  vanishes : ∀ {i : ℕ} {x : ExteriorAlgebra R M}, i ≠ n → x ∈ ⋀[R]^i M → out x = 0
  detects : ∀ x, (∀ y, out (x*y) = 0) → x = 0
  represents : ∀ f : Module.Dual R (ExteriorAlgebra R M), ∃ x, ∀ y, out (x*y) = f y

namespace Volume
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem scalar_of_rank_zero (b : Module.Basis (Fin 0) R M)
    (x : ExteriorAlgebra R M) : ∃ r : R, algebraMap R _ r = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r,rfl⟩
  | ι m =>
    have hm : m = 0 := by simpa using (b.sum_repr m).symm
    exact ⟨0,by rw [hm,map_zero,map_zero]⟩
  | add _ _ hx hy =>
    obtain ⟨r,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := hy
    exact ⟨r+s,map_add _ _ _⟩
  | mul _ _ hx hy =>
    obtain ⟨r,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := hy
    exact ⟨r*s,map_mul _ _ _⟩

def zero (b : Module.Basis (Fin 0) R M) : Volume R M 0 where
  out := algebraMapInv.toLinearMap
  vanishes := by
    intro i x hi hx
    rw [above_rank b (by simpa using Nat.pos_of_ne_zero hi : Fintype.card (Fin 0) < i),
      Submodule.mem_bot] at hx
    rw [hx,map_zero]
  detects := by
    intro x h
    obtain ⟨r,rfl⟩ := scalar_of_rank_zero b x
    specialize h 1
    change algebraMapInv (_ * 1) = 0 at h
    rw [mul_one,algebraMap_leftInverse M r] at h
    rw [h,map_zero]
  represents := by
    intro f
    refine ⟨algebraMap R _ (f 1),fun y => ?_⟩
    obtain ⟨r,rfl⟩ := scalar_of_rank_zero b y
    change algebraMapInv _ = f _
    rw [← map_mul,algebraMap_leftInverse M _,mul_comm,← smul_eq_mul,← map_smul,
      Algebra.smul_def,mul_one]

variable {n : ℕ} (V : Volume R N n) (D : Splitting R R N M)

def step : Volume R M (n+1) where
  out := V.out.comp D.takeHead
  vanishes := by
    rintro (_ | i) x hi hx
    · rw [exteriorPower,pow_zero] at hx
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hx
      simp [Splitting.takeHead,contraction,CliffordAlgebra.contractLeft_algebraMap]
    · apply V.vanishes (i := i) (by omega)
      exact map_degree D.p (lowers D.head hx)
  detects := by
    intro x h
    obtain ⟨a,b,rfl⟩ := D.expand x
    have eq (c d : ExteriorAlgebra R N) : V.out (parity a * d + b*c) = 0 := by
      rw [← D.takeHead_mul]
      exact h _
    have hb := V.detects b (fun c => by simpa using eq c 0)
    have ha := V.detects (parity a) (fun d => by simpa using eq 0 d)
    have ha' := congrArg parity ha
    rw [parity_twice,map_zero] at ha'
    rw [ha',hb,map_zero,mul_zero,add_zero]
  represents := by
    intro f
    obtain ⟨a,ha⟩ := V.represents (f.comp ((LinearMap.mul R _ D.u).comp D.lift.toLinearMap))
    obtain ⟨b,hb⟩ := V.represents (f.comp D.lift.toLinearMap)
    refine ⟨D.lift (parity a) + D.u * D.lift b,fun y => ?_⟩
    obtain ⟨c,d,rfl⟩ := D.expand y
    rw [LinearMap.comp_apply,D.takeHead_mul,parity_twice,map_add,ha,hb,map_add,add_comm]
    rfl

def ofBasis {m : ℕ} (b : Module.Basis (Fin m) R M) : Volume R M m := by
  clear D
  induction m generalizing M with
  | zero => exact zero b
  | succ n ih =>
    exact (ih (Pi.basisFun R (Fin n))).step
      ⟨(Fin.consLinearEquiv R (fun _ : Fin (n+1) => R)).trans b.equivFun.symm⟩

end Volume
end
end Commuting.Exterior
