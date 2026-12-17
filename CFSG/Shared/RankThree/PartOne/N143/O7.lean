module

public import CFSG.RankThree.PartOne.N143.O7Basic
import CFSG.ClassicalInvolution.Orders.Orthogonal
import CFSG.RankThree.PartOne.N143.O7

namespace CFSG.AGLEmbedding.KFactProofs.ThreeWeak.O73
open CFSG.RankThree.PartOne.N143.O7 (Om Iso gramM mem_iso_of_gram mem_om_of_inverted modelEquiv)
open Matrix

public theorem card_om : Nat.card ↥Om = 4585351680 := by
  have hK : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have h := CFSG.ClassicalInvolution.card_statedProj_statedOmega_quadOdd_eq_ordBC (K := ZMod 3)
    (p := 3) (f := 1) Nat.prime_three (by norm_num) (by rw [hK]; norm_num) (n := 3) le_rfl
  rw [Nat.card_congr (modelEquiv hK).toEquiv, pow_one] at h
  rw [h]
  decide

end CFSG.AGLEmbedding.KFactProofs.ThreeWeak.O73
