module

public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms

namespace CFSG.Open.StatedAPI
open CFSG.Assembly.LowTwoRank

public theorem nonempty_mulEquiv_sl_three_two_of_psl_two_seven {S : Type} [Group S]
    (h : StatedClassicalModel S .PSL 2 7 1) :
    Nonempty (S ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) := by
  obtain ⟨-, F, _, _, hF, ⟨e⟩⟩ := h
  have e' : S ≃* StatedProj (StatedSL 2 F) := e
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = Fintype.card (ZMod 7) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hF]
    norm_num
  let φ : F ≃+* ZMod 7 := FiniteField.ringEquivOfCardEq hcard
  let f₁ : StatedProj (StatedSL 2 F) ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) :=
    (projectiveSpecialLinearGroupEquivStatedProj 2 F).symm.trans
      (CFSG.ClassicalModels.projectiveSpecialLinearFieldEquiv φ (Fin 2))
  obtain ⟨e₄⟩ := CFSG.LocalAnalysis.ComponentInitial.nonempty_GL_three_two_equiv_PSL_two_seven
  let e₃ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) ≃*
      Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
    MulEquiv.ofBijective _ CFSG.LocalAnalysis.ComponentInitial.bijective_toGL_three_zmod_two
  exact ⟨((e'.trans f₁).trans e₄.symm).trans e₃.symm⟩

end CFSG.Open.StatedAPI
