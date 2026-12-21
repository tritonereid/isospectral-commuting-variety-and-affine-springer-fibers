import Commuting.V2.Orientation
import Commuting.V2.Nerve

/-! Čech cochains of the relative Hom complex. The local differential
is precomposition with contraction, with the internal Hom sign.
The Čech transitions use the inverse change of frame in the argument
and the determinant action in the result. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2
noncomputable section
universe u
variable {k R M Z : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]
  [AddCommGroup Z] [Module k Z] {m : ℕ}
set_option maxHeartbeats 650000

variable (S : Nerve k R)
namespace Nerve
variable (M Z)
def HomRow (q : ℕ) : ModuleCat.{u} R :=
  letI := Module.compHom (S.P q → FormHom k M Z) (S.base q)
  ModuleCat.of R (S.P q → FormHom k M Z)
abbrev Rows := ∀ q, S.HomRow M Z q

def HomTerm (m : ℕ) (i : ℤ) : Submodule R (S.Rows M Z) where
  carrier := {x | ∀ q, S.reg (q := q) (V := FormHom k M Z) (x q) ∧
    ∀ p, supportedOn m (q-i) (x q p)}
  zero_mem' q := ⟨fun ℓ => by
    change (fun _ : S.P q => ℓ 0) ∈ S.poly q
    rw [map_zero]
    exact (S.poly q).zero_mem,fun _ _ _ _ => rfl⟩
  add_mem' {x y} hx hy q := by
    constructor
    · intro ℓ
      change (fun p => ℓ (x q p + y q p)) ∈ S.poly q
      simpa only [Pi.add_def,map_add] using (S.poly q).add_mem ((hx q).1 ℓ) ((hy q).1 ℓ)
    intro p n hn v
    exact (congrArg₂ (· + ·) ((hx q).2 p n hn v) ((hy q).2 p n hn v)).trans (add_zero _)
  smul_mem' a x hx q := by
    constructor
    · intro ℓ
      change (fun p => ℓ (S.base q a p • x q p)) ∈ S.poly q
      simpa only [map_smul,smul_eq_mul,Pi.mul_def] using
        (S.poly q).mul_mem (S.regular q a) ((hx q).1 ℓ)
    intro p n hn v
    change S.base q a p • x q p v.val = 0
    rw [(hx q).2 p n hn v,smul_zero]

end Nerve

variable {S}
structure Twist (B : Bundle S M) (Z : Type u) [AddCommGroup Z] [Module k Z] where
  back : ∀ {q}, Fin (q+2) → S.P (q+1) → M →ₗ[k] M
  rev : ∀ {q} (a : Fin (q+2)) p, (B.f a p).comp (back a p) = LinearMap.id
  line : ∀ {q}, Fin (q+2) → S.P (q+1) → Z →ₗ[k] Z

variable (B : Bundle S M) (L : Twist B Z)
namespace Twist

def face {q : ℕ} (a : Fin (q+2)) (x : S.HomRow M Z q) : S.HomRow M Z (q+1) :=
  fun p => (L.line a p).comp
    ((x (S.drop a p)).comp (ExteriorAlgebra.map (L.back a p)).toLinearMap)

def horizontal (x : S.Rows M Z) : S.Rows M Z
  | 0 => 0
  | q+1 => ∑ a : Fin (q+2), (-1:R) ^ (a:ℕ) • face B L a (x q)

def vertical (i : ℤ) (x : S.Rows M Z) : S.Rows M Z :=
  fun q p => -((-1:k)^((q:ℤ)-i).toNat • ((x q p).comp (contraction (B.c p))))

def diff (i : ℤ) (x : S.Rows M Z) : S.Rows M Z :=
  vertical B i x + i.negOnePow • horizontal B L x

end Twist

/-- The cochain differential is completely specified by the pointwise
internal Hom rule and the Čech formula. -/
structure RelativeHom (m : ℕ) where
  d : ∀ i : ℤ, S.HomTerm M Z m i →ₗ[R] S.HomTerm M Z m (i+1)
  rule : ∀ i x, (d i x).val = Twist.diff B L i x.val
  sq : ∀ i x, d (i+1) (d i x) = 0

variable {B L}
def RelativeHom.complex (T : RelativeHom B L m) : Koszul.Complex R :=
  CochainComplex.of (fun i => ModuleCat.of R (S.HomTerm M Z m i))
    (fun i => ModuleCat.ofHom (T.d i)) fun i =>
      ModuleCat.hom_ext (LinearMap.ext (T.sq i))

instance : Subsingleton (RelativeHom B L m) where
  allEq := by
    rintro ⟨d,h,_⟩ ⟨d',h',_⟩
    have : d = d' := funext fun i => LinearMap.ext fun x =>
      Subtype.ext ((h i x).trans (h' i x).symm)
    cases this
    rfl

end
end Commuting.V2
