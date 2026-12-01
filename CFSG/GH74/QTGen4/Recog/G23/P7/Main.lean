module

public import CFSG.GH74.QTGen4.Recog.G23.P7.LeafWrappers
public import CFSG.GH74.QTGen4.Recog.G23.P7.Assembly

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.GH74.QTGen4.Recog.G23.P7

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.Quasithin.G23Type CFSG.GH74.QTGen4.Recog.G23
open scoped MatrixGroups


@[expose] def G23AtInvStmt : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T H H₁ H₂ M : Subgroup G), G23Ctx G T H H₁ H₂ M →
    LieModel G .G2 0 3 1

theorem g23AtInv_of_leaves
    (hLet : LeafLettersH) (hHF : LeafHFacts) (hChar : LeafHCharTable)
    (hZ : LeafZFitting) (hOne : LeafOneClass)
    (hVC : LeafVertexCores) (hPM : LeafPbarMixed) (hFour : LeafFourClasses) (hCor : LeafCor37)
    (hAL : LeafStepALocal) (hCoh : LeafSuzukiCoherence) (hInt : LeafSuzukiIntegers)
    (hAr : LeafStepAArith)
    (hB1 : LeafB27Abelian) (hB2 : LeafB27Normalizer) (hB3 : LeafB27Contradiction)
    (hMS : LeafMStruct) (hL5 : LeafLoc5)
    (hTri : LeafTriLetters) (hCB : LeafTriCosetBound) (hTN : LeafTriNative)
    (hGI : LeafGhatInvolCent)
    (hsimp : IsSimpleGroup Ghat) (hcard : Nat.card Ghat = 7371 * 576)
    (hconj : ∀ a b : Ghat, orderOf a = 2 → orderOf b = 2 → ∃ g, b = g * a * g⁻¹)
    (hlie : ∀ {Y : Type} [Group Y], (Y ≃* Ghat) → LieModel Y .G2 0 3 1)
    (hSL : ¬ Group.IsSolvable SL(3, ZMod 2)) : G23AtInvStmt := by
  intro G _ _ T H H₁ H₂ M hctx
  obtain ⟨e, hL⟩ := exists_lettersH ⟨hLet⟩ hctx
  have hS : Setup G T H H₁ H₂ M e := ⟨hctx, hL⟩
  have hF : HFacts H H₁ H₂ e := hS.hFacts ⟨hHF⟩
  have hO : OneClass e := hS.oneClass ⟨hOne⟩ hF (hS.zFitting ⟨hZ⟩)
  obtain ⟨M₁, M₂, hv₁, hv₂⟩ := hS.exists_vertexCores ⟨hVC⟩ hF hO
  obtain ⟨Pb, Np, Nm, hpb, hnp, hnm⟩ := hS.exists_pbarMixed ⟨hPM⟩ hF hO
  have hfour : FourClasses e := hS.fourClasses ⟨hFour⟩ hF hO hv₁ hv₂ hpb hnp hnm
  have hcor : Cor37 e M₁ M₂ Pb := hS.cor37 ⟨hCor⟩ hF hO hv₁ hv₂ hpb
  have hL3 : Local3 e H H₁ H₂ M₁ M₂ Pb Np Nm := ⟨hv₁, hv₂, hpb, hnp, hnm, hfour, hcor⟩
  have hPb9 : Nat.card Pb ≠ 9 := by
    intro h9
    obtain ⟨hD, hsyl⟩ := hS.stepALocal ⟨hAL⟩ hF hO hL3 h9
    have : Fintype G := Fintype.ofFinite G
    obtain ⟨χ, hχ⟩ := exists_hCharTable ⟨hChar⟩ hctx.one hL
    obtain ⟨X₁, X₂, ε₁, ε₂, hcoh⟩ := exists_suzukiCoherent ⟨hCoh⟩ hD hχ
    obtain ⟨x₁, x₂, har⟩ := exists_stepAArith ⟨hInt⟩ hS hF hO hD hχ hcoh
    exact false_of_stepAArith ⟨hAr⟩ har hsyl
  have hPb81 : Nat.card Pb = 81 := by
    rcases hcor.cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd h hPb9
    · exfalso
      obtain ⟨hab₁, hab₂⟩ := hS.b27Abelian ⟨hB1⟩ hF hO hL3 h
      obtain ⟨W₁, Mf, t', hst⟩ := hS.b27Normalizer ⟨hB2⟩ hF hO hL3 h hab₁ hab₂
      exact hS.b27Contradiction ⟨hB3⟩ hF hO hL3 h hab₁ hab₂ hst
    · exact h
  have hms : MStruct e M₁ M₂ := hS.mStruct ⟨hMS⟩ hF hO hL3 hPb81
  obtain ⟨W, hloc5⟩ := hS.exists_loc5 ⟨hL5⟩ hF hO hL3 hPb81 hms
  obtain ⟨f, hf, hfK⟩ := hS.triLetters ⟨hTri⟩ hF hO hL3 hloc5
  exact g23AtInv_tail hsimp hcard (card_PG_tri_le ⟨hCB⟩) (exists_native_tri ⟨hTN⟩) hconj
    (fun y hy => ghat_card_centralizer_invol ⟨hGI⟩ hy) hlie hSL hctx f hf hfK

end CFSG.GH74.QTGen4.Recog.G23.P7
