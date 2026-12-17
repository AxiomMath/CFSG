module

public import CFSG.GH74.GLS.Stage2.Bender.Thm1.P67SporClsGlue
public import CFSG.Sporadic.SmallOddCore.McLAut
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import Certificates.Kernel.SporSch.PairBT.McLF67Facts

public section

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1

open Subgroup CFSG CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.Certificates Cls67

theorem noN2_McL :
    ∀ (Y : Type) [Group Y], NativeSporadic.IsSporadic Y .McL → NoN2 Y := by
  intro Y _ hY
  obtain ⟨e⟩ := hY
  have e' : Y ≃* ↥mclP := (e : Y ≃* NativeSporadic.McL).trans mclPermEquiv
  have hcard : Nat.card (MulAut ↥mclP) ≤ 2 * Nat.card ↥mclP := by
    obtain ⟨-, -, -, -, h⟩ := CFSG.Sporadic.SmallOddCore.mcl_full_automorphism_model
    rw [h, card_mclP]
  have hcenter : Subgroup.center ↥mclP = ⊥ := by
    have : IsSimpleGroup ↥mclP :=
      @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.McL.isSimpleGroup_McL mclPermEquiv.symm
    refine EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card ?_
    rw [card_mclP]
    norm_num
  exact NoN2.of_mulEquiv e' (noN2_of_outer_card hcenter hcard CertificateChecks.KernelSporSch.McLF67.triples_mclP)

end CFSG.GH74.GLS.Stage2.Bender.Thm1
