module

public import CFSG.Foundations.Basic
public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.GLTheoremA.CatA.K148FTwoGlue
import CFSG.RankThree.PartTwo.Sec15.Item156ProofType

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4

public theorem k148Hold_card_psimple_of_quasisimple {G : Type} [Group G] [Finite G] {X M : Subgroup G}
    (hXq : CFSG.IsQuasisimple ↥X) (hZ : IsPGroup 3 (Subgroup.center ↥X)) (h3 : 3 ∣ Nat.card X)
    (hM : GLAPComponent 3 X M) : Nat.card (PSimple 3 M) * Nat.card (Subgroup.center ↥X) = Nat.card X := by
  classical
  have hO : GLAPPrimeCore 3 ↥X = ⊥ :=
    CFSG.RankThree.PartTwo.Sec15.pPrimeCore_three_eq_bot_of_isQuasisimple hXq h3 hZ
  obtain ⟨hMX, hIS, hMq⟩ := CFSG.LocalAnalysis.GLTheoremA.K148FTwo.pComp_facts hO hM
  have hsub : (M.subgroupOf X).IsSubnormal := (CFSG.Open.IsSubnormal.iff_subgroupOf hMX).1 hIS
  have hMeq : M = X := by
    rcases Monster.B.CTIB.subnormal_eq_top_or_le_center hXq hsub with h | h
    · exact le_antisymm hMX fun x hx => by
        have : (⟨x, hx⟩ : ↥X) ∈ M.subgroupOf X := h ▸ Subgroup.mem_top _
        exact this
    · exfalso
      obtain ⟨hcM, hsM⟩ := hMq
      have := hsM.toNontrivial
      have : Nontrivial ↥M :=
        CFSG.LocalAnalysis.GLTheoremA.K148FTwo.nontrivial_of_quotient (Subgroup.center ↥M)
      have hc : commutator ↥M = ⊥ := by
        rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro a _
        rw [Subgroup.mem_centralizer_iff]
        intro b _
        have hb : (⟨(b : G), hMX b.2⟩ : ↥X) ∈ Subgroup.center ↥X :=
          h (Subgroup.mem_subgroupOf.2 b.2)
        have := Subgroup.mem_center_iff.1 hb ⟨(a : G), hMX a.2⟩
        exact Subtype.ext (congrArg Subtype.val this).symm
      rw [hcM] at hc
      exact top_ne_bot hc
  subst hMeq
  let eP : PQuot 3 M ≃* ↥M := (QuotientGroup.quotientMulEquivOfEq hO).trans QuotientGroup.quotientBot
  have hcenter : (Subgroup.center ↥M).map eP.symm.toMonoidHom = Subgroup.center (PQuot 3 M) :=
    Subgroup.map_center_eq eP.symm
  let eS : PSimple 3 M ≃* ↥M ⧸ Subgroup.center ↥M :=
    QuotientGroup.congr (Subgroup.center (PQuot 3 M)) (Subgroup.center ↥M) eP
      (by rw [← Subgroup.map_center_eq eP])
  rw [Nat.card_congr eS.toEquiv]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center ↥M)).symm

end CFSG.LocalAnalysis.GLTheoremA
