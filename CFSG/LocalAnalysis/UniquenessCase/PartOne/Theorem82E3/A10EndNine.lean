module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndFive
public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.K326Dichotomy
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndNineSylow
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndSylow
import CFSG.GroupTheory.IsSylowOfMapOfKerPrimeNotDvd
import CFSG.GroupTheory.PCore.PrimeSetCore
import CFSG.GroupTheory.SteinbergBSQuotientLifting
import CFSG.LocalAnalysis.UniquenessCase.UC1K326Wreath
import CFSG.Shared.LocalAnalysis.UniquenessCase.UC1K326Setup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

open CFSG.LocalAnalysis.UniquenessCase.UC22 (Data)
open CFSG.LocalAnalysis.UniquenessCase.UC22.InS3

variable {G : Type} [Group G] [Finite G] {D : Data G}

namespace Ctx82E3.A10Frame

variable {c : Ctx82E3 D}

theorem centralizer_le_of_isSylowOf (F : A10Frame c) (hF : A10Facts F) (hK : UC326.K326P2S)
    {B : Subgroup G} (hBA : B ≤ F.A) (hB3 : Nat.card B = 3)
    {P' : Subgroup G} (hP' : CFSG.ABGLocalTools.IsSylowOf 3 P' D.M) (hAP' : F.A ≤ P')
    (hP'B : P' ≤ Subgroup.centralizer (B : Set G)) (e : ↥P' ≃* UC326.ZWr 1)
    {a : G} (haA : a ∈ F.A) (ha3 : F.deg (Subgroup.zpowers a) = 3)
    (haZ : a ∉ UC326.z2Of P') :
    Subgroup.centralizer (B : Set G) ≤ (Subgroup.centralizer (B : Set G) ⊓ D.M) ⊔
      CFSG.Open.relPPrimeCore 3 (Subgroup.centralizer (B : Set G)) := by
  classical
  have hBleP' : B ≤ P' := hBA.trans hAP'
  have hBleL : B ≤ c.L := hBA.trans (F.A_le.trans F.P_le_L)
  have hBne : B ≠ ⊥ := by
    rintro rfl
    rw [show Nat.card (⊥ : Subgroup G) = 1 from Subgroup.card_eq_one.mpr rfl] at hB3
    omega
  have hBpg : IsPGroup 3 B := IsPGroup.of_card (n := 1) (by rw [hB3]; norm_num)
  have hCa : Subgroup.centralizer ({a} : Set G) ≤ D.M := F.centralizer_le_M_of_deg_three hF haA ha3
  have hPG : CFSG.ABGLocalTools.IsSylowOf 3 P' ⊤ := isSylowOf_top_of_isSylowOf F hF hP'
  let H : Subgroup G := Subgroup.centralizer (B : Set G)
  have hHne : H ≠ ⊤ :=
    HardMathSupport.Solomon.LocalBalance.Lemma43Rest.b6_centralizer_ne_top D.standing.simple D.standing.nonab hBne
  have hcent : ∀ x ∈ P', (∀ g ∈ P', g * x = x * g) → x ^ 3 = 1 →
      H ≤ Subgroup.centralizer ({x} : Set G) :=
    fun x hxP' hxcent _ => le_centralizer_of_mem_center hBleP' hB3 hP'B e hxP' hxcent
  rcases k326_dichotomy_of_E27 (G := G) hK c.kProper (M := D.M) (P := P') (A := F.A) (H := H)
      hHne hP'B hPG (le_refl 1) e hAP' F.elemAbelian F.card_A hcent haA haZ
      hF.normalizer_A hCa with h | ⟨-, hex⟩
  · exact h
  ·
    obtain ⟨S, ⟨eS⟩⟩ := exists_sylow_quotient_zwr hP'B hPG e
    have hq : ¬ 5 ∣ Nat.card (↥H ⧸ CFSG.pPrimeCore 3 ↥H) :=
      A10Five.not_five_dvd_card (X := ↥H ⧸ CFSG.pPrimeCore 3 ↥H)
        (CFSG.pPrimeCore_quotient_eq_bot (G := ↥H) Nat.prime_three) S eS hex.1
    exact A10Five.le_sup_relPPrimeCore_of_five (M := D.M) (H := H)
      (fun R hR hR1 hRM => normalizer_le_of_isPGroup_five F hR hR1 hRM)
      (five_dvd_card_centralizer_inf F (fun x hx h => (a10Hom_eq_one_iff F hx).mp h)
        (three_le_pRank_five F) hBleL hBpg)
      hq

theorem centralizer_le_of_deg_nine (F : A10Frame c) (hF : A10Facts F) (hK : UC326.K326P2S)
    {B : Subgroup G} (hBA : B ≤ F.A) (hB3 : Nat.card B = 3) (hB9 : F.deg B = 9) :
    Subgroup.centralizer (B : Set G) ≤ (Subgroup.centralizer (B : Set G) ⊓ D.M) ⊔
      CFSG.Open.relPPrimeCore 3 (Subgroup.centralizer (B : Set G)) := by
  obtain ⟨P', hP', hAP', hP'B⟩ := F.exists_isSylowOf_le_centralizer hBA hB3 hB9
  obtain ⟨e⟩ := F.nonempty_mulEquiv_zwr hP'
  obtain ⟨a, haA, ha3, haZ⟩ := F.exists_deg_three_not_mem_z2Of hP' hAP'
  exact F.centralizer_le_of_isSylowOf hF hK hBA hB3 hP' hAP' hP'B e haA ha3 haZ

theorem centralizer_le_of_card_eq_three (F : A10Frame c) (hF : A10Facts F)
    (hK : UC326.K326P2S) {B : Subgroup G} (hBA : B ≤ F.A) (hB3 : Nat.card B = 3) :
    Subgroup.centralizer (B : Set G) ≤ (Subgroup.centralizer (B : Set G) ⊓ D.M) ⊔
      CFSG.Open.relPPrimeCore 3 (Subgroup.centralizer (B : Set G)) := by
  by_cases h9 : F.deg B = 9
  · exact F.centralizer_le_of_deg_nine hF hK hBA hB3 h9
  · exact hF.centralizer_three B hBA hB3 h9

end Ctx82E3.A10Frame

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3
