import Commuting.Mod
import Mathlib.RingTheory.Regular.Flat

namespace Commuting.Koszul
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open RingTheory.Sequence
noncomputable section
universe u
variable {R : Type u} [CommRing R] (z : R)

theorem central {K L : Complex R} (f : K ⟶ L) :
    (z • 𝟙 K) ≫ f = f ≫ (z • 𝟙 L) := by
  rw [Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

def stepIso {K L : Complex R} (e : K ≅ L) : step z K ≅ step z L where
  hom := mappingCone.map _ _ e.hom e.hom (central z _)
  inv := mappingCone.map _ _ e.inv e.inv (central z _)
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [e.hom_inv_id,mappingCone.map_id,step]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [e.inv_hom_id,mappingCone.map_id,step]

/-- Tensor by the Koszul factors for the indicated list of equations. -/
def tensor (K : Complex R) : List R → Complex R
  | [] => K
  | x :: xs => step x (tensor K xs)

/-- Restriction, one equation at a time. -/
def quotient (K : Complex R) : List R → Complex R
  | [] => K
  | x :: xs => quotient ((modulo x).obj K) xs

def coneEq {K : Complex R} {f g : K ⟶ K} (h : f = g) : mappingCone f ≅ mappingCone g := by
  subst g
  exact Iso.refl _

def baseChange (K : Complex R) : ∀ xs : List R,
    (modulo z).obj (tensor K xs) ≅ tensor ((modulo z).obj K) xs
  | [] => Iso.refl _
  | x :: xs =>
    (mappingCone.mapHomologicalComplexIso (x • 𝟙 (tensor K xs)) (modFunctor z)) ≪≫
      coneEq (mod_smul z x (tensor K xs)) ≪≫
      stepIso x (baseChange K xs)

/-- The terms of a cone are biproducts, so regularity passes to them. -/
theorem regular_cone (K : Complex R) (reg : ∀ i, IsSMulRegular (K.X i) z)
    (x : R) (i : ℤ) : IsSMulRegular ((step x K).X i) z := by
  let f := x • 𝟙 K
  let m := z • 𝟙 ((mappingCone f).X i)
  change Function.Injective (m : (mappingCone f).X i ⟶ _)
  rw [← ModuleCat.mono_iff_injective]
  constructor
  intro Z a b h
  apply (mappingCone.ext_to_iff f i (i+1) rfl a b).mpr
  have cancel (j : ℤ) (p : (mappingCone f).X i ⟶ K.X j) : a ≫ p = b ≫ p := by
    letI : Mono (z • 𝟙 (K.X j)) := (ModuleCat.mono_iff_injective _).mpr (reg j)
    apply (cancel_mono (z • 𝟙 (K.X j))).mp
    have he := congrArg (fun q => q ≫ p) h
    simp only [m,Linear.comp_smul,Linear.smul_comp,Category.comp_id] at he ⊢
    exact he
  exact ⟨cancel _ _,cancel _ _⟩

theorem regular_tensor (K : Complex R) (reg : ∀ i, IsSMulRegular (K.X i) z) (xs : List R) :
    ∀ i, IsSMulRegular ((tensor K xs).X i) z := by
  induction xs with
  | nil => exact reg
  | cons x xs ih => exact regular_cone z _ ih x

/-- The actual augmentation, with the order of elimination fixed. -/
def project (K : Complex R) : ∀ xs : List R, tensor K xs ⟶ quotient K xs
  | [] => 𝟙 _
  | x :: xs =>
    augmentation x (tensor K xs) ≫ (restrictIso x (tensor K xs)).hom ≫
      (baseChange x K xs).hom ≫ project ((modulo x).obj K) xs

theorem eliminates (K : Complex R) (xs : List R)
    (reg : ∀ i, IsWeaklyRegular (K.X i) xs) : Eliminate (project K xs) := by
  induction xs generalizing K with
  | nil => exact .iso (Iso.refl _)
  | cons x xs ih =>
    have h := fun i => (isWeaklyRegular_cons_iff _ _ _).mp (reg i)
    exact .cons x _ (regular_tensor x K (fun i => (h i).1) xs)
      (.comp (.iso (restrictIso x (tensor K xs)))
        (.comp (.iso (baseChange x K xs)) (ih _ (fun i => (h i).2))))

/-- Flatness transports regular sequences by tensoring each successive quotient. -/
theorem flat_regular (M : Type*) [AddCommGroup M] [Module R M] [Module.Flat R M]
    {xs : List R} (h : IsWeaklyRegular R xs) : IsWeaklyRegular M xs := by
  constructor
  intro i hi
  have r := h.regular_mod_prev i hi
  rw [show ∀ I : Ideal R, I • (⊤ : Ideal R) = I from Ideal.mul_top] at r
  exact ((TensorProduct.quotTensorEquivQuotSMul M _).isSMulRegular_congr _).mp
    (r.rTensor M)

/-- Lemma 2 for any number of equations and any termwise flat complex. -/
theorem lemmaTwo (K : Complex R) [∀ i, Module.Flat R (K.X i)] (xs : List R)
    (reg : IsWeaklyRegular R xs) : QuasiIso (project K xs) :=
  (eliminates K xs fun _ => flat_regular _ reg).quasiIso
end
end Commuting.Koszul
