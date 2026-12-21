import Commuting.Vanishing.Cone

/-! The matrix of a one-coordinate derived restriction with its
mapping-cone signs. -/
namespace Commuting.Vanishing.Cone
open CategoryTheory HomologicalComplex CochainComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] (K : Koszul.Complex R) (z : R) (i : ℤ)

theorem first_left (x : K.X (i+1)) : first K z i (left K z i x) = x :=
  ConcreteCategory.congr_hom (mappingCone.inl_v_fst_v (z • 𝟙 K) (i+1) i rfl) x

theorem second_left (x : K.X (i+1)) : second K z i (left K z i x) = 0 :=
  ConcreteCategory.congr_hom (mappingCone.inl_v_snd_v (z • 𝟙 K) (i+1) i (by omega)) x

def split : (T K z).X i ≃ₗ[R] (K.X (i+1) × K.X i) where
  __ := (first K z i).prod (second K z i)
  invFun p := left K z i p.1 + right K z i p.2
  left_inv := decomposition K z i
  right_inv p := by
    change (first K z i _,second K z i _) = p
    rw [map_add,map_add,first_left,first_right,second_left,second_right,add_zero,zero_add]

theorem fst_d (x : (T K z).X i) :
    (split K z (i+1) ((T K z).d i (i+1) x)).1 =
      -K.d (i+1) (i+1+1) (split K z i x).1 :=
  ConcreteCategory.congr_hom (mappingCone.d_fst_v (z • 𝟙 K) i _ _ rfl rfl) x

theorem snd_d (x : (T K z).X i) :
    (split K z (i+1) ((T K z).d i (i+1) x)).2 =
      z • (split K z i x).1 + K.d i (i+1) (split K z i x).2 :=
  ConcreteCategory.congr_hom (mappingCone.d_snd_v (z • 𝟙 K) i _ rfl) x

end
end Commuting.Vanishing.Cone
