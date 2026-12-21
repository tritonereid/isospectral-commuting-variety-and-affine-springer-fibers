import Commuting.V2.Total
import Commuting.FibreModel.Via

/-! An augmentation by sections agreeing on overlaps gives an actual
chain map into the Čech–Koszul totalization, supported in Čech degree 0. -/
namespace Commuting.V2.Double
open CategoryTheory FibreModel
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (D : Double R)

def first : D.A 0 →ₗ[R] D.All := LinearMap.pi fun
  | 0 => LinearMap.id
  | _+1 => 0

theorem total_d_val {i j : ℤ} (h : i+1=j) (x : D.part i) :
    (show D.part j from D.total.d i j x).val = D.d i x.val := by
  subst j
  rw [total_d]
  rfl

theorem first_mem {n : ℕ} {x : D.A 0} (hx : x ∈ D.E 0 n) :
    D.first x ∈ D.part (-(n:ℤ)) := by
  intro q
  cases q with
  | zero =>
    change x ∈ D.E 0 ((0:ℤ) - -↑n)
    simpa using hx
  | succ q => exact zero_mem _

theorem first_d (i : ℤ) {x : D.A 0} (hx : D.face 0 x = D.face 1 x) :
    D.d i (D.first x) = D.first (D.v 0 x) := by
  have h : D.H (D.first x) = 0 := by
    funext q
    match q with
    | 0 => rfl
    | 1 =>
      change D.alt 0 x = 0
      simp [alt_apply,Fin.sum_univ_two,hx]
    | q+2 => exact map_zero (D.alt (q+1))
  change D.V (D.first x) + (i.negOnePow : ℤ) • D.H (D.first x) = _
  rw [h,smul_zero,add_zero]
  funext q
  cases q with
  | zero => rfl
  | succ q => exact map_zero (D.v _)

structure Augmentation (θ : A →+* R) (K : Koszul.Complex A) where
  form : ∀ n : ℕ, K.X (-(n:ℤ)) →ₛₗ[θ] D.A 0
  degree : ∀ (n : ℕ) x, form n x ∈ D.E 0 n
  overlap : ∀ n x, D.face 0 (form n x) = D.face 1 (form n x)
  zero : ∀ x, D.v 0 (form 0 x) = 0
  comm : ∀ n x, D.v 0 (form (n+1) x) = form n (K.d _ _ x)

namespace Augmentation
variable {D} {θ : A →+* R} {K : Koszul.Complex A} (a : D.Augmentation θ K)

def lift (n : ℕ) : K.X (-(n:ℤ)) ⟶ (via θ D.total).X (-(n:ℤ)) :=
  ConcreteCategory.ofHom (C := ModuleCat A) {
    toFun := fun x => ⟨D.first (a.form n x),D.first_mem (a.degree n x)⟩
    map_add' := fun x y => Subtype.ext ((congrArg D.first (map_add (a.form n) x y)).trans
      (map_add D.first _ _))
    map_smul' := fun r x => Subtype.ext ((congrArg D.first (map_smulₛₗ (a.form n) r x)).trans
      (map_smul D.first _ _)) }

def component : ∀ i, K.X i ⟶ (via θ D.total).X i
  | 0 => a.lift 0
  | Int.negSucc n => a.lift (n+1)
  | Int.ofNat (_+1) => 0

theorem negative (n : ℕ) : a.component (-(n:ℤ)) = a.lift n := by cases n <;> rfl

theorem positive (i : ℤ) (hi : 0 < i) : a.component i = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑(n+1) := ⟨(i-1).toNat,by omega⟩
  rfl

def chain : K ⟶ via θ D.total where
  f := a.component
  comm' i j h := by
    change i+1=j at h
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -(n:ℤ) := ⟨(-j).toNat,by omega⟩
      have hi : i = -(↑(n+1):ℤ) := by omega
      subst i
      rw [negative,negative]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext ((D.total_d_val h ⟨_,D.first_mem (a.degree _ x)⟩).trans
        ((D.first_d _ (a.overlap _ x)).trans (congrArg D.first (a.comm n x))))
    · have hi : i = 0 := by omega
      subst i
      rw [a.positive 1 (by decide),Limits.comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext ((D.total_d_val h ⟨_,D.first_mem (a.degree 0 x)⟩).trans
        ((D.first_d _ (a.overlap 0 x)).trans ((congrArg D.first (a.zero x)).trans (map_zero _))))
    rw [a.positive i (by omega),a.positive j (by omega),Limits.zero_comp,Limits.comp_zero]

theorem chain_val (n : ℕ) (x : K.X (-(n:ℤ))) :
    (show D.part (-(n:ℤ)) from a.chain.f _ x).val = D.first (a.form n x) := by
  change (show D.part (-(n:ℤ)) from a.component _ x).val = _
  rw [negative]
  rfl

end Augmentation
end
end Commuting.V2.Double
