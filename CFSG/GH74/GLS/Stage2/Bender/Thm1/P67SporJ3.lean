module

public import CFSG.GH74.GLS.Stage2.Bender.Thm1.P67SporClsGlue
public import CFSG.Sporadic.SmallOddCore.J3Aut
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import Certificates.Kernel.SporSch.PairBT.J3F67Facts

public section

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1

open Subgroup CFSG CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.Certificates Cls67

theorem noN2_J3 :
    ∀ (Y : Type) [Group Y], NativeSporadic.IsSporadic Y .J3 → NoN2 Y := by
  intro Y _ hY
  obtain ⟨e⟩ := hY
  have e' : Y ≃* ↥j3P := (e : Y ≃* NativeSporadic.J3).trans j3PermEquiv
  have hcard : Nat.card (MulAut ↥j3P) ≤ 2 * Nat.card ↥j3P := by
    obtain ⟨-, -, -, -, h⟩ := CFSG.Sporadic.SmallOddCore.ctuc_j3_full_automorphism_permutation_model
    rw [h, card_j3P]
  have hcenter : Subgroup.center ↥j3P = ⊥ := by
    have : IsSimpleGroup ↥j3P :=
      @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.J3.isSimpleGroup_J3 j3PermEquiv.symm
    refine EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card ?_
    rw [card_j3P]
    norm_num
  exact NoN2.of_mulEquiv e' (noN2_of_outer_card hcenter hcard CertificateChecks.KernelSporSch.J3F67.triples_j3P)

end CFSG.GH74.GLS.Stage2.Bender.Thm1
