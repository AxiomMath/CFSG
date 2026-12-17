module

public import CFSG.HardMathSupport.Malle.Coordinator.CaseTwoSieve
public import CFSG.HardMathSupport.Malle.LocalAction.ReeF4SocleFacts
public import CFSG.LieType.Ree.LargeReeInvolutionTwoCentralizers
import CFSG.LieType.Ree.LargeReeInvolutionFusion
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.HardMathSupport.Malle.LocalAction

open CFSG.AGLEmbedding CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Ree.ReeTag

theorem not_fifteen_dvd_centralizer_orders :
    ¬ 15 ∣ (2 ^ (2 * 2 + 1)) ^ 12 * (2 ^ (2 * 2 + 1) - 1) * ((2 ^ (2 * 2 + 1)) ^ 2 + 1) ∧
    ¬ 15 ∣ (2 ^ (2 * 2 + 1)) ^ 10 * ((2 ^ (2 * 2 + 1)) ^ 2 - 1) := by
  norm_num

theorem not_fifteen_dvd_card_centralizer_reeGamma
    {F : Type} [Field F] [Finite F] [CharP F F4.prime] (hF : Nat.card F = 2 ^ (2 * 2 + 1))
    (s : F4.reeGamma F 2) (hs1 : s ≠ 1) (hss : s * s = 1) :
    ¬ 15 ∣ Nat.card (Subgroup.centralizer ({s} : Set (F4.reeGamma F 2))) := by
  have hs2 : (s : ModGL F4.tag F) ^ 2 = 1 := by
    rw [pow_two, ← Subgroup.coe_mul, hss, Subgroup.coe_one]
  have hs1' : (s : ModGL F4.tag F) ≠ 1 := fun h => hs1 (Subtype.ext h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzcard, htcard, -⟩ :=
    large_Ree_two_involution_centralizers 2 (by norm_num) F hF
  have hconj : ∀ s₀ : ModGL F4.tag F, ∀ x ∈ F4.reeGamma F 2, x * (s : ModGL F4.tag F) * x⁻¹ = s₀ →
      Nat.card (F4.reeGamma F 2 ⊓ Subgroup.centralizer {s₀} : Subgroup (ModGL F4.tag F)) =
        Nat.card (Subgroup.centralizer ({s} : Set (F4.reeGamma F 2))) := by
    intro s₀ x hx hxs
    rw [card_centralizer_subgroup, ← hxs]
    exact card_inf_centralizer_conj hx
  rcases (large_Ree_every_involution_fuses 2 (by norm_num) F hF).1 s s.2 hs2 hs1' with
    ⟨x, hx, hxs⟩ | ⟨x, hx, hxs⟩
  · rw [sylowH_zero_eq_centralZ] at hxs
    rw [← hconj _ x hx hxs, hzcard]
    exact not_fifteen_dvd_centralizer_orders.1
  · rw [← hconj _ x hx hxs, htcard]
    exact not_fifteen_dvd_centralizer_orders.2

theorem reeF4InvolutionCentralizerCoprime_of_certs :
    Coordinator.ReeF4InvolutionCentralizerCoprime := by
  intro K _ _ d hd e s hs1 hss
  obtain ⟨F, _, _, _, hF, ⟨eΓ⟩⟩ := exists_reeGamma_model hd e
  have hs1' : eΓ s ≠ 1 := fun h => hs1 (eΓ.injective (by rw [h, map_one]))
  have hss' : eΓ s * eΓ s = 1 := by rw [← map_mul, hss, map_one]
  rw [← card_centralizer_equiv eΓ s]
  exact not_fifteen_dvd_card_centralizer_reeGamma hF (eΓ s) hs1' hss'

end CFSG.HardMathSupport.Malle.LocalAction
