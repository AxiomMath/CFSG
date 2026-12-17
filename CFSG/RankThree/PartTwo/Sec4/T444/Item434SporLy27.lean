module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporProof
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporE81Kit
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import Certificates.Kernel.LyE81.Facts
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SporLyE81Data

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.Blueprint CFSG.LocalCores
open CFSG.Sporadic.Ly (J gA gB lyEquivJ isSimpleGroup_J card_J toMat_matA)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)
open Certificates.certificate3085 (lySeed)

namespace Item434SporLy

theorem rp_A : Rp CFSG.Sporadic.Ly.Native.matA (gA lySeed) := by
  show CFSG.Sporadic.He.Native.toMat 5 111 CFSG.Sporadic.Ly.Native.matA = _
  rw [toMat_matA]
  rfl

theorem rp_B : Rp CFSG.Sporadic.Ly.Native.matB (gB lySeed) := by
  show CFSG.Sporadic.He.Native.toMat 5 111 CFSG.Sporadic.Ly.Native.matB = _
  rw [CFSG.Sporadic.Ly.toMat_matB]
  rfl

end Item434SporLy

section Families


theorem item434Spor_Ly_27 :
    Item434Spor_Ly_27 := by
  intro G₀ _ _ hG₀ H G _ _ f hf hker A M Q hc hL h27
  obtain ⟨e₀⟩ := hL
  obtain ⟨b⟩ := CFSG.Sporadic.Bridge.Ly.nonempty_mulEquiv
  have b₀ : NativeSporadic.Ly ≃* Spor .Ly := b
  have e : layer G ⧸ Subgroup.center (layer G) ≃* J lySeed :=
    e₀.trans (b₀.symm.trans (lyEquivJ lySeed))
  have hZ : Subgroup.center (layer G) = ⊥ := by
    rcases hc.card_layerStar with h9 | ⟨-, hZ⟩
    · have : Nat.card hc.layerStar = 27 := h27
      omega
    · exact hZ
  have : IsSimpleGroup (J lySeed) := isSimpleGroup_J
  have hcen : Subgroup.center (J lySeed) = ⊥ :=
    EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card (by rw [card_J]; norm_num)
  have hout : ¬ 3 ∣ Nat.card (Outer (J lySeed)) := by
    have e' : NativeSporadic.Ly ≃* J lySeed := lyEquivJ lySeed
    have hq : Nat.card (Outer NativeSporadic.Ly) = Nat.card (Outer (J lySeed)) :=
      Item434SporLy.card_outer_congr_sub (J lySeed) (X := NativeSporadic.Ly) e'
    rw [← hq]
    have h' : Nat.card (Outer NativeSporadic.Ly) = 1 ∨ Nat.card (Outer NativeSporadic.Ly) = 2 :=
      CFSG.RankThree.PartOne.SPOR.card_outer_Ly
    rcases h' with h | h <;> rw [h] <;> norm_num
  have hgA : gA lySeed ∈ J lySeed := Subgroup.subset_closure (Set.mem_insert _ _)
  have hgB : gB lySeed ∈ J lySeed := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact (Item434SporE81.false_of_e27 hc e hcen hout
    (fun P hP hP27 => Item434SporLy.exists_e81_of_lyE81Check Item434SporLy.lyE81
      Item434SporLy.rp_A Item434SporLy.rp_B (J := J lySeed) hgA hgB HardMathSupport.Foote.E27.factorization_J
      CertificateChecks.KernelLyE81.lyE81Check_true hP hP27) hZ h27).elim

end Families

end CFSG.RankThree.PartTwo.Sec4
