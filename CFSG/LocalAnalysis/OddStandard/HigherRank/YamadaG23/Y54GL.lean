module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
import CFSG.Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open CFSG.Open CFSG.OddStandard.HigherRank.G2Three.Sec1 Module

variable {F : Type} [Group F]

private def addEquivLinearEquiv (A : Type*) [AddCommGroup A] [Module (ZMod 2) A] :
    (A ≃+ A) ≃ (A ≃ₗ[ZMod 2] A) where
  toFun f := f.toLinearEquiv fun c _x => ZMod.map_smul (f : A →+ A) c _x
  invFun g := g.toAddEquiv
  left_inv _f := AddEquiv.ext fun _x => rfl
  right_inv _g := LinearEquiv.ext fun _x => rfl

private def linearEquivToMulAut {F : Type} [CommGroup F] [Module (ZMod 2) (Additive F)]
    (E : Additive F ≃ₗ[ZMod 2] Additive F) : MulAut F where
  toFun x := (E (Additive.ofMul x)).toMul
  invFun x := (E.symm (Additive.ofMul x)).toMul
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [ofMul_mul, toMul_add]

@[simp]
private lemma linearEquivToMulAut_apply {F : Type} [CommGroup F] [Module (ZMod 2) (Additive F)]
    (E : Additive F ≃ₗ[ZMod 2] Additive F) (x : F) :
    linearEquivToMulAut E x = (E (Additive.ofMul x)).toMul := rfl

theorem gl_card (hF : IsE 3 F) : Nat.card (MulAut F) = 168 := by
  have hcomm := isE_three_comm hF
  let : CommGroup F := { ‹Group F› with mul_comm := hcomm }
  have h2 : ∀ x : F, x ^ 2 = 1 := fun x => hF.1.2 x trivial
  let : Module (ZMod 2) (Additive F) :=
    AddCommGroup.zmodModule (n := 2) fun x => by
      rw [← toMul_eq_one, toMul_nsmul, h2]
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF.2]; norm_num)
  have : Fintype (Additive F) := Fintype.ofFinite (Additive F)
  have hcardV : Fintype.card (Additive F) = 8 := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr Additive.ofMul, hF.2]
    norm_num
  have hfr := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive F)
  rw [hcardV, ZMod.card] at hfr
  have hfin : Module.finrank (ZMod 2) (Additive F) = 3 := by
    have h : (2 : ℕ) ^ Module.finrank (ZMod 2) (Additive F) = 2 ^ 3 := by
      rw [← hfr]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
  let e : Additive F ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    LinearEquiv.ofFinrankEq (Additive F) (Fin 3 → ZMod 2) (by rw [hfin, Module.finrank_fin_fun])
  let φ : (Additive F ≃ₗ[ZMod 2] Additive F) ≃* Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive F)).symm.trans
      ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).trans
        (Matrix.GeneralLinearGroup.toLin (n := Fin 3) (R := ZMod 2)).symm)
  calc Nat.card (MulAut F)
      = Nat.card (AddAut (Additive F)) :=
          Nat.card_congr (MulEquiv.toAdditive (G := F) (H := F))
      _ = Nat.card (Additive F ≃ₗ[ZMod 2] Additive F) :=
          Nat.card_congr (addEquivLinearEquiv (Additive F))
      _ = Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :=
          Nat.card_congr φ.toEquiv
      _ = 168 := by
          rw [Matrix.card_GL_field]
          decide

theorem gl_trans2 (hF : IsE 3 F) {a b a' b' : F} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (ha' : a' ≠ 1) (hb' : b' ≠ 1) (hab' : a' ≠ b') :
    ∃ α : MulAut F, α a = a' ∧ α b = b' := by
  have hcomm := isE_three_comm hF
  let : CommGroup F := { ‹Group F› with mul_comm := hcomm }
  have h2 : ∀ x : F, x ^ 2 = 1 := fun x => hF.1.2 x trivial
  let : Module (ZMod 2) (Additive F) :=
    AddCommGroup.zmodModule (n := 2) fun x => by
      rw [← toMul_eq_one, toMul_nsmul, h2]
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF.2]; norm_num)
  have : Fintype (Additive F) := Fintype.ofFinite (Additive F)
  have hcardV : Fintype.card (Additive F) = 8 := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr Additive.ofMul, hF.2]
    norm_num
  have hfr := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive F)
  rw [hcardV, ZMod.card] at hfr
  have hfin : Module.finrank (ZMod 2) (Additive F) = 3 := by
    have h : (2 : ℕ) ^ Module.finrank (ZMod 2) (Additive F) = 2 ^ 3 := by
      rw [← hfr]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
  have ha0 : Additive.ofMul a ≠ 0 := fun h => ha (ofMul_eq_zero.mp h)
  have hb0 : Additive.ofMul b ≠ 0 := fun h => hb (ofMul_eq_zero.mp h)
  have hab0 : Additive.ofMul a ≠ Additive.ofMul b :=
    fun h => hab (Additive.ofMul.injective h)
  obtain ⟨B, hB0, hB1⟩ := exists_basis_pair hfin ha0 hb0 hab0
  have ha0' : Additive.ofMul a' ≠ 0 := fun h => ha' (ofMul_eq_zero.mp h)
  have hb0' : Additive.ofMul b' ≠ 0 := fun h => hb' (ofMul_eq_zero.mp h)
  have hab0' : Additive.ofMul a' ≠ Additive.ofMul b' :=
    fun h => hab' (Additive.ofMul.injective h)
  obtain ⟨B', hB0', hB1'⟩ := exists_basis_pair hfin ha0' hb0' hab0'
  refine ⟨linearEquivToMulAut (B.equiv B' (Equiv.refl (Fin 3))), ?_, ?_⟩
  · rw [linearEquivToMulAut_apply, ← hB0, Basis.equiv_apply, Equiv.refl_apply, hB0']; rfl
  · rw [linearEquivToMulAut_apply, ← hB1, Basis.equiv_apply, Equiv.refl_apply, hB1']; rfl

end CFSG.OddStandard.HigherRank.YamadaG23
