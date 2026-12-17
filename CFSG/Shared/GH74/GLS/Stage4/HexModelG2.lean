module

public import CFSG.GH74.GLS.Stage4.HexModelG2
import CFSG.GH74.GLS.SP.Local.SPLFaith

namespace CFSG.ASVolI
open CFSG.GH74.BNPair
open CFSG.GH74.GLS.SP
open CFSG.GH74.GLS.Stage4.Hex
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.Adjoint
variable {K : Type} [Field K]

public theorem burnsideF4gG2Two_faithful (hK : Nat.card K = 2) :
    FaithfulOnBuilding (hexQuotPre (g2Data K)).B (hexQuotPre (g2Data K)).N
      (hexQuotPre (g2Data K)).w₁ (hexQuotPre (g2Data K)).w₂ := by
  have := (hexQuotRGD2 (g2Data K)).cartan_normal
  refine (hexQuotRGD2 (g2Data K)).faithful (hexQuotRGD2_gen (g2Data K)) ?_
  intro g hg _
  have h0 : (⨆ i : Fin 2, torus (τ := Tag.G2) K i) = ⊥ := by
    rw [iSup_eq_bot]
    exact burnsideF4h_g2_torus_eq_bot hK
  rw [h0, Subgroup.map_bot] at hg
  exact Subgroup.mem_bot.1 hg

end CFSG.ASVolI
