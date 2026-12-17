module

public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms
import CFSG.Quasithin.Background.F6CatRecogOut

namespace CFSG.Quasithin.S153E59
open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

public theorem card_mulAut_statedSL_three_two : Nat.card (MulAut ↥(StatedSL 3 (ZMod 2))) = 336 := by
  have h7 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨e₄⟩ := CFSG.LocalAnalysis.ComponentInitial.nonempty_GL_three_two_equiv_PSL_two_seven
  let e₃ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) ≃* GL (Fin 3) (ZMod 2) :=
    MulEquiv.ofBijective _ CFSG.LocalAnalysis.ComponentInitial.bijective_toGL_three_zmod_two
  let e₁ : ↥(StatedSL 3 (ZMod 2)) ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) :=
    (specialLinearGroupEquivStatedSL 3 (ZMod 2)).symm
  let e₅ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) ≃*
      StatedProj (StatedSL 2 (ZMod 7)) := projectiveSpecialLinearGroupEquivStatedProj 2 (ZMod 7)
  let ε : ↥(StatedSL 3 (ZMod 2)) ≃* StatedProj (StatedSL 2 (ZMod 7)) :=
    e₁.trans (e₃.trans (e₄.trans e₅))
  have hcard : Nat.card (StatedProj (StatedSL 2 (ZMod 7))) = 168 := by
    rw [← Nat.card_congr ε.toEquiv, Open.StatedAPI.card_statedSL_three_zmod_two]
  have := CFSG.Quasithin.F6.card_mulAut_psl_two_prime (K := ZMod 7) (p := 7) (by norm_num)
    (by simp)
  rw [Nat.card_congr (MulAut.congr ε).toEquiv, this, hcard]

end CFSG.Quasithin.S153E59
