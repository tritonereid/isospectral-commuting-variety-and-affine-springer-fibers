import Commuting.Syzygy.Slot

/-! Two ways to add a term on the left. In general we take generators
of the relations and generators of the next cohomology group. In the
exact tail, once the relations are projective, they suffice. -/
namespace Commuting.Syzygy
open CategoryTheory Function Module Vanishing
noncomputable section
universe u
variable {R : Type u} [CommRing R] {K : Koszul.Complex R} {i : ℤ}
    (S : Slot K (i+1))

theorem extend [IsNoetherianRing R] [Module.Finite R (K.homology i)] :
    ∃ U : Slot K i, Nonempty (Link U S) := by
  obtain ⟨n,a,ha,ha'⟩ := cycles_cover K i
  obtain ⟨m,b,hb⟩ := Module.Finite.exists_fin' R S.rel
  let f := S.rel.subtype.comp b
  have hf : LinearMap.range f ≤ S.rel := by rintro _ ⟨x,rfl⟩; exact (b x).property
  obtain ⟨t,ht⟩ := S.lift f hf
  let P := (Fin m → R) × (Fin n → R)
  let d : P →ₗ[R] S.term := f.comp (LinearMap.fst _ _ _)
  let u : P →ₗ[R] K.X i := t.coprod a
  have hu (x : P) : S.map (d x) = K.d i (i+1) (u x) := by
    change S.map (f x.1) = K.d i (i+1) (t x.1 + a x.2)
    rw [ht,map_add,show K.d i (i+1) (a x.2) = 0 from ha _,add_zero]
  have hr : LinearMap.range d = S.rel := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact (b x.1).property
    intro z hz
    obtain ⟨x,hx⟩ := hb ⟨z,hz⟩
    exact ⟨(x,0),congrArg Subtype.val hx⟩
  have hc (x : P) (hx : x ∈ LinearMap.ker d) : u x ∈ Z K i := by
    change d x = 0 at hx
    change K.d i (i+1) (u x) = 0
    rw [← hu,hx,map_zero]
  have ho (y : K.X i) (hy : y ∈ Z K i) :
      ∃ x ∈ LinearMap.ker d, u x - y ∈ B K i := by
    obtain ⟨x,hx⟩ := ha' y hy
    refine ⟨(0,x),map_zero f,?_⟩
    change t 0 + a x - y ∈ _
    rwa [map_zero,zero_add]
  exact ⟨⟨ModuleCat.of R P,inferInstanceAs (Module.Finite R P),
    inferInstanceAs (Module.Projective R P),LinearMap.ker d,u,hc,ho⟩,⟨d,rfl,hr,hu⟩⟩

theorem last [IsNoetherianRing R] (h : Limits.IsZero (K.homology i))
    (h' : Limits.IsZero (K.homology (i+1))) [Module.Projective R S.ker] :
    ∃ U : Slot K i, Nonempty (Link U S) ∧ Subsingleton U.ker ∧
      (Subsingleton S.ker → Subsingleton U.term) := by
  have hr : LinearMap.range S.ker.subtype = S.rel := by
    rw [Submodule.range_subtype,S.all_rel h']
  obtain ⟨u,hu⟩ := S.lift S.ker.subtype hr.le
  let U : Slot K i := {
    term := ModuleCat.of R S.ker
    finite := inferInstanceAs (Module.Finite R S.ker)
    proj := inferInstanceAs (Module.Projective R S.ker)
    ker := ⊥
    map := u
    cycles := by
      intro x hx
      rw [Submodule.mem_bot] at hx
      rw [hx,map_zero]; exact zero_mem _
    onto := by
      intro y hy
      refine ⟨0,zero_mem _,?_⟩
      rw [map_zero,zero_sub]
      exact neg_mem ((exact_iff K i).mp h hy) }
  exact ⟨U,⟨S.ker.subtype,LinearMap.ker_eq_bot.mpr S.ker.injective_subtype,hr,hu⟩,
    inferInstanceAs (Subsingleton (↥(⊥ : Submodule R S.ker))),fun hs => hs⟩

end
end Commuting.Syzygy
