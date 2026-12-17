module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CenterHopf
public import CFSG.Assembly.Defs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient

public section

namespace CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs

open CFSG.AGLEmbedding

theorem not_nine_dvd_card_center_of_griess {Q S : Type} [Group Q] [Finite Q] [Group S]
    (hQ : Group.IsPerfect Q) (e : Q ⧸ Subgroup.center Q ≃* S)
    (hS : ¬ 9 ∣ Nat.card (CFSG.Open.griessHopfMultiplier S)) :
    ¬ 9 ∣ Nat.card (Subgroup.center Q) :=
  fun h9 => hS (dvd_trans h9 (card_center_dvd_card_griessHopfMultiplier hQ e))

