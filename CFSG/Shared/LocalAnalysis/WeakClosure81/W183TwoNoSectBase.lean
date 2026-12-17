module

public import CFSG.LocalAnalysis.WeakClosure81.W183TwoNoSectBase
import CFSG.LocalAnalysis.ComponentClassification.CatFC.AltSevenNotLie
import CFSG.LocalAnalysis.OddStandard.AltStdSecLookupNum

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open CFSG.Blueprint (LieModel OddLieType)
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor)
open scoped commutatorElement

public theorem w183b5_noPsp45Factor_perm (hO : LieOrderFormulasInput) (n : ℕ) :
    NoPsp45Factor (Equiv.Perm (Fin n)) := by
  by_cases hn : n ≤ 6
  · refine NoPsp45Factor.of_not_dvd fun T _ hT hd => ?_
    have h720 : Nat.card (Equiv.Perm (Fin n)) ∣ 720 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact (Nat.factorial_dvd_factorial hn : Nat.factorial n ∣ Nat.factorial 6)
    exact (hT.card_facts hO).2.1 (hd.trans h720)
  · have h7 : 7 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    refine NoPsp45Factor.of_index_two hO (alternatingGroup (Fin n))
      alternatingGroup.index_eq_two ?_
    have : IsSimpleGroup (alternatingGroup (Fin n)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    refine NoPsp45Factor.of_isSimpleGroup fun T _ hT => ⟨fun e => ?_⟩
    obtain ⟨t, m, p, f, hp, hp2, hadm, hY⟩ := hT.oddLieType
    have hodd : CFSG.Blueprint.OddLieType (alternatingGroup (Fin n)) :=
      ⟨t, m, p, f, hp, hp2, hadm, hY.of_mulEquiv e.symm⟩
    rcases (by omega : n = 7 ∨ n = 8 ∨ 9 ≤ n) with rfl | rfl | h9
    · exact CFSG.ComponentClassification.CatFC.not_oddLieType_alt7 hO hodd
    · have : Nat.card T = 20160 := by
        rw [← Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
          Fintype.card_fin]
        decide
      exact (hT.card_facts hO).2.2.1 this
    · exact CFSG.OddStandard.AltStdSec.not_oddLieType_alt hO h9 hodd

end CFSG.LocalAnalysis.WeakClosure81
