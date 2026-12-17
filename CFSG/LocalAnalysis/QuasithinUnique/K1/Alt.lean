module

public import CFSG.LocalAnalysis.QuasithinUnique.K1.AltGroup
import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.DicksonClassification
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14
import CFSG.Shared.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14
import CFSG.Shared.ThirdParty.QiuzhenCFSG.Glauberman.DicksonClassification

public section

namespace CFSG.QuasithinUnique.K1

open scoped MatrixGroups

namespace Alt

theorem alternating_five_isBender {X : Type} [Group X]
    (e : X ≃* alternatingGroup (Fin 5)) : CFSG.Open.fusionIsBenderGroup X := by
  have hPSLsimple : IsSimpleGroup PSL(2, GaloisField 2 2) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by
      rw [GaloisField.card 2 2 (by norm_num)]
      norm_num)
  have hfin : Finite PSL(2, GaloisField 2 2) :=
    Nat.finite_of_card_ne_zero (by rw [card_psl_two_four]; norm_num)
  obtain ⟨e5⟩ := nonempty_mulEquiv_alternatingGroup_five_of_card_sixty
    (G := PSL(2, GaloisField 2 2)) card_psl_two_four
  exact Or.inl ⟨2, le_rfl, ⟨e.trans e5.symm⟩⟩

end Alt

theorem k1_alt : K1FamilyRecognition AltFamily := by
  intro G _ _ H S U L hD hP w hwU hwS hwL _hchar
  obtain ⟨n, hn5, hn8, ⟨φ⟩⟩ := hP
  by_cases h5 : n = 5
  · subst h5
    exact Alt.alternating_five_isBender φ
  · exfalso
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl | rfl | rfl
    · exact Alt.false_of_qlevel hD Alt.R6_isPGroup Alt.qlevelFalse_six φ hwU hwS hwL
    · exact Alt.false_of_qlevel hD Alt.R7_isPGroup Alt.qlevelFalse_seven φ hwU hwS hwL
    · exact Alt.false_of_qlevel hD Alt.R8_isPGroup Alt.qlevelFalse_eight φ hwU hwS hwL

end CFSG.QuasithinUnique.K1
