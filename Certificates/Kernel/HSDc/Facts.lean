module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHSFacts
import Certificates.Kernel.HSDc.Final
import Certificates.Kernel.HSQuot.Final
import Certificates.Kernel.HSA312.Struct
import Certificates.Kernel.HSA312.Y1
import Certificates.Kernel.HSA312.Y2
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHSDc
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHSBase
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHSKInputs
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatIncl
import CFSG.Quasithin.EmptyFaithful.GoldschmidtA312HsKInputs
import CFSG.Quasithin.EmptyFaithful.GoldschmidtA312HsPCore
import CFSG.Quasithin.EmptyFaithful.GoldschmidtA312HsMemBase
import CFSG.Quasithin.Background.A312SporHSKInputs
import CFSG.Quasithin.Background.A312SporHSBase
import all CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHSBase
import all CFSG.Blueprint.NativeSporadic

set_option maxRecDepth 100000

namespace CertificateChecks.HSF

open CFSG.QuasithinUnique CFSG.QuasithinUnique.Ch1.SporLat CFSG.QuasithinUnique.Ch1.SporLat.HS
open CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.SmallF2
open CFSG.Sporadic.HS.Native (hsData)
open CFSG.Quasithin.A312S CFSG.Quasithin.A312S.HS CFSG.Quasithin.A312Hs

theorem hs_o2OK_K : O2OK ptAct hsLatK hsOtK := by
  have h := CFSG.KD.HSDc.facts
  refine ⟨by rw [HSK.mw_size h]; rfl, fun j hj => ?_⟩
  have hj' : j < 5 := by rw [HSK.mw_size h] at hj; exact hj
  have hOm : hsLatK.Om[j]!.lbl.size = #[1, 15, 21, 3, 3][j]! := by
    have e := h.2.2.2.2.2.2.2.1
    have hjO : j < hsLatK.Om.size := by
      have := congrArg Array.size e
      simp only [Array.size_map] at this
      rw [this]
      simpa using hj'
    rw [← e, getElem!_pos _ j hjO, getElem!_pos _ j (by simpa using hjO), Array.getElem_map]
  refine ⟨by rw [hOm]; interval_cases j <;> rfl, ?_⟩
  have h1 := (HSK.mems_ok' h hj').1
  rw [← HSK.msize h hj'] at h1
  have hlt := (HSK.om_spec (HSK.good_m h hj') HSK.delta_lt h1).2
  rw [HSK.Om_get hj', HSK.Ot_get hj']
  refine HSK.ot_spec (letters := hsSTabs.toArray) (M := fun l => CFSG.KD.HSDc.L (Nat.add 2 l))
    (fun l hl => HSK.good_s h (by simpa [HSK.sTabs_len] using hl)) (fun x hx p hp => ?_)
    (HSK.mems_ok' h hj').2
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact hlt i hi p (by rwa [getElem!_pos _ i hi])

theorem hs_spec : HSLatSpec :=
  ⟨HSK.hsK_membersOK CFSG.KD.HSDc.facts, (HSK.dc_facts CFSG.KD.HSDc.facts).1,
    (HSK.dc_facts CFSG.KD.HSDc.facts).2, hs_o2OK_K, CFSG.KD.HSDc.facts.2.2.2.2.2.2.2.1,
    CFSG.KD.HSDc.facts.2.2.2.2.2.2.2.2.2⟩

section Lat

variable (hHSLat : HSLat)

include hHSLat

theorem o2_card (j : ℕ) (hj : j < 5) :
    Nat.card (CFSG.Open.pCoreOf 2 ((hsCtx hHSLat).Y j)) = 2 ^ 9 / #[1, 8, 8, 2, 2][j]! := by
  have hJ : j < (hsCtx hHSLat).J := by rw [hs_J]; exact hj
  rw [((hsCtx hHSLat).memStmt_default (hs_o2OK hHSLat) hJ).2.1]
  change 2 ^ 9 / hsOtK[j]!.lbl.size = _
  rw [hs_Ot_size hHSLat j hj]

omit hHSLat in
theorem quot1 : HSQuot1Fact := by
  intro hSL N hN hp
  have hjJ : 1 < (hsCtx hSL).J := by rw [hs_J]; norm_num
  have h1 := (hsCtx hSL).quot_bound hjJ hsB (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) hsQuot1
    hsQuotEnumK.1 hsQuotEnumK.2.1 hsQuotEnumK.2.2 3840 CFSG.KD.HSQuot.quot1 N hp
  have h2 : Nat.card ((hsCtx hSL).Y 1) = 7680 := by
    rw [hs_member_card hSL 1 (by norm_num)]; rfl
  change Nat.card (((hsCtx hSL).Y 1) ⧸ N) ≤ 2
  omega

theorem incl_iff {j jj : ℕ} (hj : j < 5) (hjj : jj < 5) :
    (hsCtx hHSLat).Y j ≤ (hsCtx hHSLat).Y jj ↔ jj ∈ hsIncl[j]! := by
  have hJ := hs_J hHSLat
  rw [(hsCtx hHSLat).Y_le_iff (by omega) (by omega)]
  exact inclPt_iff.mp CFSG.KD.HSA312.struct.1 j hj jj hjj

omit hHSLat in
theorem incl : HSInclFact := by
  intro hSL j hj jj hjj
  exact incl_iff hSL (j := j) (jj := jj) hj hjj

omit hHSLat in
theorem struct : HSStructFact := by
  intro hSL
  have hp1 : Nat.card (CFSG.pCore 2 ↥((hsCtx hSL).Y 1)) = 2 ^ 6 :=
    CFSG.Quasithin.A312Ru.card_pCore_of_pCoreOf ((o2_card hSL 1 (by norm_num)).trans (by norm_num))
  have hp2 : Nat.card (CFSG.pCore 2 ↥((hsCtx hSL).Y 2)) = 2 ^ 6 :=
    CFSG.Quasithin.A312Ru.card_pCore_of_pCoreOf ((o2_card hSL 2 (by norm_num)).trans (by norm_num))
  refine ⟨?_, ?_, fun N _ hp => ?_⟩
  · have hj : 1 < (hsCtx hSL).J := by rw [hs_J]; norm_num
    obtain ⟨x, hxY, h0, hinj, hmul, hconj⟩ :=
      explOK_sound (hsCtx hSL) (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) hj CFSG.KD.HSA312.struct.2.1
    exact isZ4StarExtra2_pCore_of_data rfl hxY h0 hinj hmul hconj hp1
  · have hj : 2 < (hsCtx hSL).J := by rw [hs_J]; norm_num
    obtain ⟨x, hxY, h0, hinj, hmul, hconj⟩ :=
      explOK_sound (hsCtx hSL) (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) hj CFSG.KD.HSA312.struct.2.2
    exact isZ4Cubed_pCore_of_data rfl hxY h0 hinj hmul hconj hp2
  · have hj : 2 < (hsCtx hSL).J := by rw [hs_J]; norm_num
    have h1 := (hsCtx hSL).quot_bound hj hsB (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts)
      CFSG.Quasithin.A312Hs.hsQuot2 hsQuot2EnumK.1 hsQuot2EnumK.2.1 hsQuot2EnumK.2.2 10752 CFSG.KD.HSQuot.quot2 N hp
    have h2 : Nat.card ((hsCtx hSL).Y 2) = 10752 := by
      rw [hs_member_card hSL 2 (by norm_num)]
      rfl
    omega

theorem hsE1_tabs : genTabs hsData.n (hsE1 hHSLat) = hsL1K := by
  rw [hsE1, (hsCtx hHSLat).Y_letters (by rw [hs_J]; norm_num)]
  rfl

theorem hsE1_size : (hsE1 hHSLat).toArray.size = 4 := by
  rw [List.size_toArray, ← genTabs_length (n := hsData.n), hsE1_tabs]
  exact CFSG.KD.HSA312.y1.1

theorem hsE1_hel : ∀ l < (hsE1 hHSLat).toArray.size,
    hsL1K.toArray.getD l #[] = (tab hsData.n ((hsE1 hHSLat).toArray.getD l 1)).toArray := by
  rw [← hsE1_tabs]
  exact genTabs_hel (hsE1 hHSLat)

theorem hsZ4Elt_tab : (tab hsData.n (hsZ4Elt hHSLat)).toArray = hsZ4K := by
  have hw : ∀ l ∈ hsZ4Word, l < (hsE1 hHSLat).toArray.size := by
    rw [hsE1_size]
    decide
  rw [hsZ4K, wordTabA_eq (hsE1 hHSLat).toArray hsL1K.toArray (hsE1_hel hHSLat) hsZ4Word hw]
  rfl

theorem hsEElts_tabs : genTabs hsData.n (hsEElts hHSLat) = hsEK := by
  have hw : ∀ w ∈ hsEWords, ∀ l ∈ w, l < (hsE1 hHSLat).toArray.size := by
    rw [hsE1_size]
    decide
  unfold genTabs hsEElts hsEK
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw'
  rw [Function.comp_apply, wordTabA_eq (hsE1 hHSLat).toArray hsL1K.toArray (hsE1_hel hHSLat) w (hw w hw')]

theorem hs_V1 :
    CFSG.Quasithin.IsZ4StarExtra2 ↥(Subgroup.closure {x | x ∈ hsZ4Elt hHSLat :: hsEElts hHSLat}) ∧
    Nat.card (Subgroup.closure {x | x ∈ hsZ4Elt hHSLat :: hsEElts hHSLat}) = 64 := by
  have h := CFSG.KD.HSA312.y1.2.2.2
  rw [← hsZ4Elt_tab hHSLat, ← hsEElts_tabs hHSLat] at h
  exact z4StarOK_spec (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) (hsZ4Elt hHSLat) (hsEElts hHSLat) h

omit hHSLat in
theorem a1 : HSA1Fact := by
  intro hSL
  refine ⟨(hs_V1 hSL).1, (hs_V1 hSL).2, ?_⟩
  have hodd : hsLatK.Om[1]!.lbl.size % 2 = 1 := by
    rw [hs_Om_size hSL 1 (by norm_num)]
    rfl
  refine pCoreOf_eq_closure_of_fixes (hsCtx hSL) (by rw [hs_J]; norm_num) hodd _ (fun g hg => ?_) ?_
  · have ht : (tab hsData.n g).toArray ∈ hsZ4K :: hsEK := by
      rw [← hsZ4Elt_tab hSL, ← hsEElts_tabs hSL, ← genTabs_cons]
      exact tab_mem_genTabs hg
    exact fixes_of_fixLabs (List.all_eq_true.mp CFSG.KD.HSA312.y1.2.2.1 _ ht)
  · rw [(hs_V1 hSL).2, o2_card hSL 1 (by norm_num)]
    rfl

theorem hsE2_tabs : genTabs hsData.n (hsE2 hHSLat) = hsL2K := by
  rw [hsE2, (hsCtx hHSLat).Y_letters (by rw [hs_J]; norm_num)]
  rfl

omit hHSLat in
theorem hsL2_size : hsL2K.toArray.size = 4 := by
  rw [List.size_toArray]
  exact CFSG.KD.HSA312.y2.1

theorem hsE2_size : (hsE2 hHSLat).toArray.size = 4 := by
  rw [List.size_toArray, ← genTabs_length (n := hsData.n), hsE2_tabs]
  exact CFSG.KD.HSA312.y2.1

theorem hsE2_hel : ∀ l < (hsE2 hHSLat).toArray.size,
    hsL2K.toArray.getD l #[] = (tab hsData.n ((hsE2 hHSLat).toArray.getD l 1)).toArray := by
  rw [← hsE2_tabs]
  exact genTabs_hel (hsE2 hHSLat)

omit hHSLat in
theorem hs_hM : ∀ l < hsL2K.toArray.size, ∀ i : Fin 3,
    e8Col (hsVMats.getD l []) i = e8Vec fun r => hsMat l r i := by
  rw [hsL2_size]
  decide +kernel

theorem hs_hv (i : Fin 3) : (tab hsData.n (hsV hHSLat i)).toArray = hsVTabsK.getD i #[] := by
  have hw : ∀ i : Fin 3, ∀ l ∈ hsVWords.getD i [], l < (hsE2 hHSLat).toArray.size := by
    rw [hsE2_size]
    decide
  have h1 : hsVTabsK.getD i #[] = wordTabA hsL2K.toArray hsData.n (hsVWords.getD i []) := by
    fin_cases i <;> rfl
  rw [h1, wordTabA_eq (hsE2 hHSLat).toArray hsL2K.toArray (hsE2_hel hHSLat) _ (hw i)]
  rfl

theorem hs_e8 : E8Basis (hsV hHSLat) ∧ ∀ l < hsL2K.toArray.size, ∀ i : Fin 3,
    hsLetter hHSLat l * hsV hHSLat i * (hsLetter hHSLat l)⁻¹ = e8Elt (hsV hHSLat) fun r => hsMat l r i := by
  refine e8_of_check (B := hsB) (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) (hs_hv hHSLat)
    (fun l hl => ?_) hs_hM CFSG.KD.HSA312.y2.2.1
  rw [hsLetter, hsE2_hel hHSLat l (by rw [hsE2_size]; exact hsL2_size ▸ hl)]

theorem hsWElts_tabs : genTabs hsData.n (hsWElts hHSLat) = hsWK := by
  have hw : ∀ w ∈ hsWWords, ∀ l ∈ w, l < (hsE2 hHSLat).toArray.size := by
    rw [hsE2_size]
    decide
  unfold genTabs hsWElts hsWK
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw'
  rw [Function.comp_apply, wordTabA_eq (hsE2 hHSLat).toArray hsL2K.toArray (hsE2_hel hHSLat) w (hw w hw')]

theorem hs_W : CFSG.Quasithin.IsZ4Cubed ↥(Subgroup.closure {x | x ∈ hsWElts hHSLat}) ∧
    Nat.card (Subgroup.closure {x | x ∈ hsWElts hHSLat}) = 64 := by
  have h := CFSG.KD.HSA312.y2.2.2.2.2
  rw [← hsWElts_tabs hHSLat] at h
  exact z4CubedOK_spec (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts) (hsWElts hHSLat) h

omit hHSLat in
theorem a2 : HSA2Fact := by
  intro hSL
  refine ⟨by simpa using hsE2_size hSL, (hs_e8 hSL).1,
    fun l hl i => (hs_e8 hSL).2 l (by rw [hsL2_size]; exact hl) i,
    (hs_W hSL).1, (hs_W hSL).2, ?_⟩
  have hodd : hsLatK.Om[2]!.lbl.size % 2 = 1 := by
    rw [hs_Om_size hSL 2 (by norm_num)]
    rfl
  refine pCoreOf_eq_closure_of_fixes (hsCtx hSL) (by rw [hs_J]; norm_num) hodd _ (fun g hg => ?_) ?_
  · have ht : (tab hsData.n g).toArray ∈ hsWK := by
      rw [← hsWElts_tabs hSL]
      exact tab_mem_genTabs hg
    exact fixes_of_fixLabs (List.all_eq_true.mp CFSG.KD.HSA312.y2.2.2.2.1 _ ht)
  · rw [(hs_W hSL).2, o2_card hSL 2 (by norm_num)]
    rfl

end Lat

end CertificateChecks.HSF

public section

namespace CertificateChecks.HSF

open CFSG.QuasithinUnique.Ch1.SporLat.HS CFSG.Quasithin.A312S

theorem facts :
    HSLatSpec ∧ HSQuot1Fact ∧ HSInclFact ∧ HSStructFact ∧ HSA1Fact ∧ HSA2Fact := by
  have : HSLat := ⟨hs_spec⟩
  exact ⟨hs_spec, quot1, incl, struct, a1, a2⟩

end CertificateChecks.HSF
