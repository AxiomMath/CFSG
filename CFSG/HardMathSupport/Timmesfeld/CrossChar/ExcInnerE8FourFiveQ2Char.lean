module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.CentralizerTrivialQ2
public import CFSG.RankThree.Classical.SL2SemilinearRoots

public section

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.RankThree.Classical CFSG.HardMathSupport.Timmesfeld.LangTorus
open scoped MatrixGroups

set_option linter.unusedSectionVars false


section CharTwo

variable {τ : Tag} {L : Type} [Field L] [CharP L 2]

theorem rootSL2_uSL_two (β : Fin τ.rank → ℤ) (c : L) :
    rootSL2 τ L β (uSL c) = pinnedX τ L β c := by
  rw [rootSL2_uSL_eq]
  rcases pinnedSign_eq τ β with h | h <;> rw [h]
  · simp
  · simp [CharTwo.neg_eq]

theorem rootSL2_neg_two {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (A : SL2 L) :
    rootSL2 τ L (-β) A = rootSL2 τ L β (conjSL swapGL A) := by
  have h := MonoidHom.eq_of_eqOn_dense (sl2_closure_upper_lower (K := L))
    (f := rootSL2 τ L (-β)) (g := (rootSL2 τ L β).comp (conjSL swapGL)) ?_
  · exact DFunLike.congr_fun h A
  rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · change rootSL2 τ L (-β) (uSL c) = rootSL2 τ L β (conjSL swapGL (uSL c))
    rw [rootSL2_uSL_two]
    have : conjSL swapGL (uSL c : SL2 L) = vSL c := conjSL_swap_sl2Upper c
    rw [this, RankThree.Chevalley.rootSL2_vSL_of_charTwo hβ]
  · change rootSL2 τ L (-β) (vSL c) = rootSL2 τ L β (conjSL swapGL (vSL c))
    rw [RankThree.Chevalley.rootSL2_vSL_of_charTwo (IsRoot.neg hβ), neg_neg]
    have : conjSL swapGL (vSL c : SL2 L) = uSL c := conjSL_swap_sl2Lower c
    rw [this, rootSL2_uSL_two]

theorem conj_rootSL2_two (w : WeylGroup τ)
    {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (A : SL2 L) :
    canonicalRep (coxeterSystem τ) L w * rootSL2 τ L γ A *
        (canonicalRep (coxeterSystem τ) L w)⁻¹ = rootSL2 τ L (w • γ) A := by
  have h := MonoidHom.eq_of_eqOn_dense (sl2_closure_upper_lower (K := L))
    (f := (MulAut.conj (canonicalRep (coxeterSystem τ) L w)).toMonoidHom.comp (rootSL2 τ L γ))
    (g := rootSL2 τ L (w • γ)) ?_
  · exact DFunLike.congr_fun h A
  rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · change canonicalRep (coxeterSystem τ) L w * rootSL2 τ L γ (uSL c) *
      (canonicalRep (coxeterSystem τ) L w)⁻¹ = rootSL2 τ L (w • γ) (uSL c)
    rw [rootSL2_uSL_two, rootSL2_uSL_two, QuasithinUnique.K1.canonicalRep_conj_charTwo w hγ]
  · change canonicalRep (coxeterSystem τ) L w * rootSL2 τ L γ (vSL c) *
      (canonicalRep (coxeterSystem τ) L w)⁻¹ = rootSL2 τ L (w • γ) (vSL c)
    rw [RankThree.Chevalley.rootSL2_vSL_of_charTwo hγ, RankThree.Chevalley.rootSL2_vSL_of_charTwo ((isRoot_smul_iff w).2 hγ),
      QuasithinUnique.K1.canonicalRep_conj_charTwo w (IsRoot.neg hγ), smul_neg]

end CharTwo

end CFSG.HardMathSupport.Timmesfeld.CrossChar
