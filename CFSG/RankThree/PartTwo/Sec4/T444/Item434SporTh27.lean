module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporProof
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporE81Kit
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporE81Gen
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import Certificates.Kernel.ThLocal.E81Glue

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.Blueprint CFSG.LocalCores
open CFSG.Sporadic.Th (J gA gB thEquivJ th_kernel_facts
  rowsMatrix_rowsOf_seedA rowsMatrix_rowsOf_seedB)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)

namespace Item434SporTh

end Item434SporTh

section Families

theorem item434Spor_Th_27 :
    Item434Spor_Th_27 := by
  intro G₀ _ _ hG₀ H G _ _ f hf hker A M Q hc hL h27
  obtain ⟨e₀⟩ := hL
  obtain ⟨b⟩ := CFSG.Sporadic.Bridge.Th.nonempty_mulEquiv
  have b₀ : NativeSporadic.Th ≃* Spor .Th := b
  have e : layer G ⧸ Subgroup.center (layer G) ≃* J := e₀.trans (b₀.symm.trans thEquivJ)
  have hZ : Subgroup.center (layer G) = ⊥ := by
    rcases hc.card_layerStar with h9 | ⟨-, hZ⟩
    · have : Nat.card hc.layerStar = 27 := h27
      omega
    · exact hZ
  have : IsSimpleGroup J := CFSG.Sporadic.Th.Kernel.isSimpleGroup_J th_kernel_facts
  have hcen : Subgroup.center J = ⊥ :=
    EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card (by rw [Sporadic.Th.Max3.natCard_J]; norm_num)
  have hout : ¬ 3 ∣ Nat.card (Outer J) := by
    have e' : NativeSporadic.Th ≃* J := thEquivJ
    have hq : Nat.card (Outer NativeSporadic.Th) = Nat.card (Outer J) :=
      Item434SporLy.card_outer_congr_sub J (X := NativeSporadic.Th) e'
    rw [← hq]
    have h' : Nat.card (Outer NativeSporadic.Th) = 1 :=
      CFSG.RankThree.PartOne.SPOR.card_outer_Th
    rw [h']
    norm_num
  have hgA : gA ∈ J := Subgroup.subset_closure (Set.mem_insert _ _)
  have hgB : gB ∈ J := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact (Item434SporE81.false_of_e27 hc e hcen hout
    (fun P hP hP27 => by
      obtain ⟨Q, z, hQJ, hQ, hz3, hz1, hzQ, hzc, hgood⟩ := CertificateChecks.KernelThLocal.th_e81_9521
      have hQ' : Nat.card Q = 3 ^ (Nat.card J).factorization 3 := by
        rw [HardMathSupport.Timmesfeld.SporadicBalance.ThLocal.factorization_J, hQ]
      refine Item434SporE81.exists_e81_of_e27_ambient hQJ hQ' hz3 hz1 hzQ hzc le_rfl (by omega)
        (fun s hs hs3 hsz => ?_) hP hP27
      obtain ⟨E, hEQ, hE, hE81, hsE, hzE⟩ := hgood s hs hs3 hsz
      exact ⟨E, hEQ.trans hQJ, hE, hE81, hsE, hzE⟩) hZ h27).elim

end Families

end CFSG.RankThree.PartTwo.Sec4
