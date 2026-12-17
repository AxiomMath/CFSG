module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.ComponentClassification.SimpleEvenOrder

namespace CFSG.GH74.GLS.Prop27
open CFSG
open Subgroup

public theorem even_card_of_quasisimple {K : Type*} [Group K] [Finite K] (hK : IsQuasisimple K) :
    Even (Nat.card K) := by
  obtain ⟨-, hs, hnab⟩ := hK
  have heven := (CFSG.ComponentClassification.SimpleEvenOrder.nonabelian_simple_even hnab).1
  obtain ⟨k, hk⟩ := Subgroup.card_quotient_dvd_card (center K)
  rw [hk]
  exact heven.mul_right k

end CFSG.GH74.GLS.Prop27
