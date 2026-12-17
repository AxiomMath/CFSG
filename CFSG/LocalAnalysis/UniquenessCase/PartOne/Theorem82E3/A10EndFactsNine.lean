module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndDefs
public import CFSG.LocalAnalysis.UniquenessCase.UC1K326S
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndFive
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndGamma
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndNineSylow
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10EndSylow
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.K326Dichotomy
import CFSG.GroupTheory.GL52.Basic
import CFSG.GroupTheory.IsSylowOfMapOfKerPrimeNotDvd
import CFSG.GroupTheory.PCore.PrimeSetCore
import CFSG.GroupTheory.SteinbergBSQuotientLifting
import CFSG.LocalAnalysis.UniquenessCase.UC1K326Wreath
import CFSG.RankThree.PartTwo.Sec10.Item104
import CFSG.Shared.LocalAnalysis.UniquenessCase.UC1K326Setup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

open CFSG.LocalAnalysis.UniquenessCase.UC22 (Data)
open CFSG.LocalAnalysis.UniquenessCase.UC22.InS3

variable {G : Type} [Group G] [Finite G] {D : Data G}

namespace Ctx82E3.A10Frame

variable {c : Ctx82E3 D}

private theorem centralizer_le_M_of_deg_three_aux (F : A10Frame c)
    (hN1 : ∀ B ≤ F.A, Nat.card B = 3 → F.deg B = 3 →
      Subgroup.normalizer (B : Set G) ≤ D.M)
    {a : G} (haA : a ∈ F.A) (ha3 : F.deg (Subgroup.zpowers a) = 3) :
    Subgroup.centralizer ({a} : Set G) ≤ D.M := by
  have haL : a ∈ c.L := F.P_le_L (F.A_le haA)
  have ha1 : a ≠ 1 := F.ne_one_of_deg_ne_zero haL (by rw [ha3]; norm_num)
  refine le_trans ?_ (hN1 (Subgroup.zpowers a) (Subgroup.zpowers_le.mpr haA)
    (F.card_zpowers_of_mem_A haA ha1) ha3)
  rw [Subgroup.zpowers_eq_closure, ← Subgroup.centralizer_closure]
  exact Subgroup.centralizer_le_normalizer _

private theorem isSylowOf_top_of_isSylowOf_M_aux (F : A10Frame c)
    (hNA : Subgroup.normalizer (F.A : Set G) ≤ D.M)
    {P' : Subgroup G} (hP' : CFSG.ABGLocalTools.IsSylowOf 3 P' D.M) :
    CFSG.ABGLocalTools.IsSylowOf 3 P' ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hPGtop : CFSG.ABGLocalTools.IsSylowOf 3 F.P ⊤ := isSylowOf_top F hNA
  refine CFSG.ABGLocalTools.isSylowOf_of_card (P := P') (K := ⊤) le_top ?_
  calc Nat.card P' = 3 ^ (Nat.card D.M).factorization 3 := hP'.card_eq
    _ = Nat.card F.P := F.sylow.card_eq.symm
    _ = 3 ^ (Nat.card (⊤ : Subgroup G)).factorization 3 := hPGtop.card_eq

theorem centralizer_le_of_deg_nine_of_normalizer (F : A10Frame c)
    (hK : UC22.InS3.UC326.K326P2S)
    (hN1 : ∀ B ≤ F.A, Nat.card B = 3 → F.deg B = 3 →
      Subgroup.normalizer (B : Set G) ≤ D.M)
    (hNA : Subgroup.normalizer (F.A : Set G) ≤ D.M) {B : Subgroup G} (hBA : B ≤ F.A)
    (hB3 : Nat.card B = 3) (hB9 : F.deg B = 9) :
    Subgroup.centralizer (B : Set G) ≤ (Subgroup.centralizer (B : Set G) ⊓ D.M) ⊔
      CFSG.Open.relPPrimeCore 3 (Subgroup.centralizer (B : Set G)) := by
  obtain ⟨P', hP', hAP', hP'B⟩ := F.exists_isSylowOf_le_centralizer hBA hB3 hB9
  obtain ⟨e⟩ := F.nonempty_mulEquiv_zwr hP'
  obtain ⟨a, haA, ha3, haZ⟩ := F.exists_deg_three_not_mem_z2Of hP' hAP'
  classical
  have hBleP' : B ≤ P' := hBA.trans hAP'
  have hBleL : B ≤ c.L := hBA.trans (F.A_le.trans F.P_le_L)
  have hBne : B ≠ ⊥ := by
    rintro rfl
    rw [show Nat.card (⊥ : Subgroup G) = 1 from Subgroup.card_eq_one.mpr rfl] at hB3
    omega
  have hBpg : IsPGroup 3 B := IsPGroup.of_card (n := 1) (by rw [hB3]; norm_num)
  have hCa : Subgroup.centralizer ({a} : Set G) ≤ D.M :=
    centralizer_le_M_of_deg_three_aux F hN1 haA ha3
  have hPG : CFSG.ABGLocalTools.IsSylowOf 3 P' ⊤ :=
    isSylowOf_top_of_isSylowOf_M_aux F hNA hP'
  let H : Subgroup G := Subgroup.centralizer (B : Set G)
  have hHne : H ≠ ⊤ :=
    HardMathSupport.Solomon.LocalBalance.Lemma43Rest.b6_centralizer_ne_top D.standing.simple D.standing.nonab hBne
  have hcent : ∀ x ∈ P', (∀ g ∈ P', g * x = x * g) → x ^ 3 = 1 →
      H ≤ Subgroup.centralizer ({x} : Set G) :=
    fun x hxP' hxcent _ => le_centralizer_of_mem_center hBleP' hB3 hP'B e hxP' hxcent
  rcases k326_dichotomy_of_E27 (G := G) hK c.kProper (M := D.M) (P := P') (A := F.A) (H := H)
      hHne hP'B hPG (le_refl 1) e hAP' F.elemAbelian F.card_A hcent haA haZ
      hNA hCa with h | ⟨-, hex⟩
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

theorem normalizer_le_of_centralizer_le_of_normalizer_A (F : A10Frame c)
    (hNA : Subgroup.normalizer (F.A : Set G) ≤ D.M) {Q : Subgroup G} (hQA : Q ≤ F.A)
    (hCQ : Subgroup.centralizer (Q : Set G) ≤ D.M) : Subgroup.normalizer (Q : Set G) ≤ D.M := by
  classical
  let C : Subgroup G := Subgroup.centralizer (Q : Set G)
  have hAC : F.A ≤ C := by
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    exact (congrArg (fun z : ↥F.A => (z : G))
      (F.elemAbelian.1.is_comm.comm ⟨a, ha⟩ ⟨q, hQA hq⟩)).symm
  obtain ⟨S, hAS⟩ : ∃ S : Sylow 3 ↥C, F.A.subgroupOf C ≤ (S : Subgroup C) :=
    F.elemAbelian.isPGroup.comap_subtype.exists_le_sylow
  let T : Subgroup G := (S : Subgroup C).map C.subtype
  have hTsyl : CFSG.ABGLocalTools.IsSylowOf 3 T C := ⟨S, rfl⟩
  have hAT : F.A ≤ T := by
    intro a ha
    exact Subgroup.mem_map.mpr
      ⟨⟨a, hAC ha⟩, hAS (Subgroup.mem_subgroupOf.mpr ha), rfl⟩
  have hTA : Subgroup.normalizer (T : Set G) ≤ Subgroup.normalizer (F.A : Set G) :=
    normalizer_le_normalizer_A_of_isPGroup F hNA hTsyl.isPGroup hAT
  intro n hn
  have hCmap : C.map (MulAut.conj n).toMonoidHom = C := by
    rw [show C = Subgroup.centralizer (Q : Set G) from rfl,
      ← CFSG.GroupTheory.GL52.centralizer_map_conj n Q]
    exact congrArg (fun H : Subgroup G => Subgroup.centralizer (H : Set G))
      (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn)
  have hTnsyl : CFSG.ABGLocalTools.IsSylowOf 3
      (T.map (MulAut.conj n).toMonoidHom) C := by
    have h := GH74.Generic.isSylowOf_map_conj_aux hTsyl n
    rw [hCmap] at h
    exact h
  obtain ⟨k, hkC, hkT⟩ := hTsyl.exists_mem_conj hTnsyl
  have hks : k⁻¹ * n ∈ Subgroup.normalizer (T : Set G) := mem_normalizer_of_conj hkT
  have hksM : k⁻¹ * n ∈ D.M := hNA (hTA hks)
  have hkM : k ∈ D.M := hCQ hkC
  have hn_eq : n = k * (k⁻¹ * n) := by group
  rw [hn_eq]
  exact D.M.mul_mem hkM hksM

end Ctx82E3.A10Frame

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3
