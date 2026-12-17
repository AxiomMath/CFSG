module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic

public section

namespace CFSG.Quasithin.JonesParshall.Curtis

open Matrix

abbrev G5 : Type := SpecialLinearGroup (Fin 5) (ZMod 2)

@[expose] def xE (s : Fin 4) : G5 :=
  SpecialLinearGroup.transvection (Fin.castSucc_lt_succ (i := s)).ne 1

@[expose] def yE (s : Fin 4) : G5 :=
  SpecialLinearGroup.transvection (Fin.castSucc_lt_succ (i := s)).ne' 1

@[expose] def sE (s : Fin 4) : G5 := xE s * yE s * xE s

@[expose] def IsUpU (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Prop :=
  ∀ a b : Fin 5, (b < a → M a b = 0) ∧ (a = b → M a b = 1)

@[expose] def IsLoU (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Prop :=
  ∀ a b : Fin 5, (a < b → M a b = 0) ∧ (a = b → M a b = 1)

instance (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Decidable (IsUpU M) := by
  unfold IsUpU
  haveI : ∀ a : Fin 5, Decidable (∀ b : Fin 5, (b < a → M a b = 0) ∧ (a = b → M a b = 1)) :=
    fun _ => Fintype.decidableForallFintype
  exact Fintype.decidableForallFintype

instance (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Decidable (IsLoU M) := by
  unfold IsLoU
  haveI : ∀ a : Fin 5, Decidable (∀ b : Fin 5, (a < b → M a b = 0) ∧ (a = b → M a b = 1)) :=
    fun _ => Fintype.decidableForallFintype
  exact Fintype.decidableForallFintype

@[expose] def upMat (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ZMod 2) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, c₀, c₁, c₂, c₃; 0, 1, c₄, c₅, c₆; 0, 0, 1, c₇, c₈; 0, 0, 0, 1, c₉; 0, 0, 0, 0, 1]

@[expose] def IsQs (s : Fin 4) (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Prop :=
  IsUpU M ∧ M s.castSucc s.succ = 0

instance (s : Fin 4) (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Decidable (IsQs s M) := by
  unfold IsQs
  infer_instance

abbrev xM (s : Fin 4) : Matrix (Fin 5) (Fin 5) (ZMod 2) := (xE s : Matrix (Fin 5) (Fin 5) (ZMod 2))

abbrev yM (s : Fin 4) : Matrix (Fin 5) (Fin 5) (ZMod 2) := (yE s : Matrix (Fin 5) (Fin 5) (ZMod 2))

end CFSG.Quasithin.JonesParshall.Curtis

end

namespace CFSG.Quasithin.H13.Orbit
open CFSG.Quasithin.JonesParshall
open CFSG.Quasithin.JonesParshall.Curtis
open scoped Matrix

public theorem card_G5 : Nat.card G5 = 9999360 := by
  have hdet : ∀ g : GL (Fin 5) (ZMod 2), (g : Matrix (Fin 5) (Fin 5) (ZMod 2)).det = 1 := by
    intro g
    have h : (g : Matrix (Fin 5) (Fin 5) (ZMod 2)).det ≠ 0 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero _
    generalize (g : Matrix (Fin 5) (Fin 5) (ZMod 2)).det = a at h ⊢
    revert a
    decide
  let e : G5 ≃ GL (Fin 5) (ZMod 2) :=
    { toFun := Matrix.SpecialLinearGroup.toGL
      invFun := fun g => ⟨g, hdet g⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext (Matrix.SpecialLinearGroup.coe_GL_coe_matrix _) }
  rw [Nat.card_congr e, Matrix.card_GL_field, ZMod.card, Fin.prod_univ_five]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

end CFSG.Quasithin.H13.Orbit
