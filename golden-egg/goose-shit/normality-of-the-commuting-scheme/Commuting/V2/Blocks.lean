import Commuting.V2.Nerve
import Commuting.LayerV2.Regular
import Commuting.GlobalDual.Triangular

/-! Split each term of the Čech totalization in the frame of its
first vertex. Regularity is required before and after reconstruction. -/
namespace Commuting.V2
open CategoryTheory Module Exterior LayerV2 GlobalDual
noncomputable section
universe u
variable {k R M N T : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup T] [Module k T] {r : ℕ}
  {S : Nerve k R} (B : Bundle S M) (U : Bundle S N)
  (D : Splitting k T N M) (b : Basis (Fin r) k T)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace Bundle

abbrev Term (i : ℤ) := ↥(B.double.part i)
def value {i : ℤ} (x : B.Term i) (q : ℕ) (p : S.P q) : W k M (q-i) :=
  ⟨x.val q p,(x.property q).2 p⟩

theorem term_ext {i : ℤ} {x y : B.Term i}
    (h : ∀ q (p : S.P q), x.val q p = y.val q p) : x = y :=
  Subtype.ext (funext fun q => funext (h q))

def block (i : ℤ) (j : ℕ) (s : Indices r j) : B.Term i →ₗ[R] U.Term (i+j) where
  toFun x := ⟨fun q p => read D b j s (x.val q p),fun q =>
    ⟨fun ℓ => (x.property q).1 (ℓ.comp (read D b j s)),fun p => by
      rw [show (q:ℤ)-(i+j) = q-i-j by omega]
      exact read_mem D b (q-i) j s (B.value x q p)⟩⟩
  map_add' _ _ := U.term_ext fun _ _ => map_add _ _ _
  map_smul' a x := U.term_ext fun q p => map_smul (read D b j s) (S.base q a p) (x.val q p)

def split (i : ℤ) : B.total.X i →ₗ[R] Blocks U.total r i :=
  LinearMap.pi fun j => LinearMap.pi fun s => B.block U D b i j s

def slot {i : ℤ} (y : Blocks U.total r i) (q : ℕ) (p : S.P q) (j : ℕ) (s : Indices r j) :
    W k N (q-i-j) :=
  ⟨(y j s).val q p,by
    rw [show (q:ℤ)-i-j = q-(i+j) by omega]
    exact (U.value (i := i+j) (y j s) q p).property⟩

def coordEquiv (i : ℤ) : B.total.X i ≃ₗ[R] Blocks U.total r i :=
  LinearEquiv.ofBijective (B.split U D b i) (by
    constructor
    · intro x y h
      apply B.term_ext
      intro q p
      apply congrArg Subtype.val (show B.value x q p = B.value y q p from ?_)
      apply (coord D b (q-i)).injective
      funext j s
      exact Subtype.ext (congrArg (fun z : Blocks U.total r i => (z j s).val q p) h)
    · intro y
      let w q (p : S.P q) := (coord D b (q-i)).symm (U.slot y q p)
      refine ⟨⟨fun q p => (w q p).val,fun q => ⟨?_,fun p => (w q p).property⟩⟩,?_⟩
      · exact regular_symm D b (q-i) (S.poly q) (U.slot y q)
          (fun j s => ((y j s).property q).1)
      funext j s
      apply U.term_ext (i := i+j)
      intro q p
      exact congrArg (fun z => (z j s).val) ((coord D b (q-i)).apply_symm_apply (U.slot y q p)))

end Bundle
end
end Commuting.V2
