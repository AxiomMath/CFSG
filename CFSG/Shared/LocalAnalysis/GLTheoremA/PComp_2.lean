module

public import CFSG.LocalAnalysis.SeitzReduction.F4PilotSwapBLiftLift
public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.GLTheoremA.PComp

namespace CFSG.LocalAnalysis.GLTheoremA.S265A
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.SeitzReduction.F4Pilot (OddSchurTrivial)
variable {Ω : Type} [Group Ω] [Finite Ω]

public theorem center_pQuot_eq_bot_of_oddSchur {X J : Subgroup Ω} (hJ : GLAPComponent 3 X J)
    (hS : OddSchurTrivial (PSimple 3 J)) : Subgroup.center (PQuot 3 J) = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq := isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hJ
  have hodd : Odd (Nat.card ↥(QuotientGroup.mk' (Subgroup.center (PQuot 3 J))).ker) := by
    rw [QuotientGroup.ker_mk']
    obtain ⟨k, hk⟩ := (l227_isPGroup_center_pQuot Nat.prime_three J).exists_card_eq
    rw [hk]
    exact Odd.pow (by decide)
  have hinj := hS (PQuot 3 J) ⟨hq.1⟩ (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _).le hodd
  rw [← QuotientGroup.ker_mk' (Subgroup.center (PQuot 3 J))]
  exact (MonoidHom.ker_eq_bot_iff _).2 hinj

end CFSG.LocalAnalysis.GLTheoremA.S265A
