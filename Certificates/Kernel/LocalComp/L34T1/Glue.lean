
module

public import Certificates.Kernel.LocalComp.L34T1.Chk
public import Certificates.Kernel.LocalComp.L34Para.Final
public import Certificates.Kernel.LocalComp.L34ScanFinal
public import CFSG.Certificates.Kernel.L34Scan2Sound
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsNoFrobCertInputs
public import Certificates.Data.SolMaxL34Graph
import CFSG.Certificates.Kernel.Spor.RawOrbEval
import CFSG.Init.Data.Array.Basic

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelLC.L34T1

open CFSG.KC.Enum CFSG.KS CFSG.KS.Prim CFSG.KS.Raw CFSG.KC.BfsPin CFSG.KC.L34K CFSG.KC.L34KSnd
open CFSG.KC.L34Scan2 CFSG.KC.L34W CertificateChecks.KernelLC.L34X
open CertificateChecks.KernelLC.L34Cert CertificateChecks.KernelLC.L34Para
open CFSG.PSL3Four.Native CFSG.ComponentClassification.GrSLit.L34Facts
open CFSG.KLie.CT (andB orB notB)

theorem hG : GensG L34R.G := fun j hj => ⟨bindR.2 j hj, cnG hj⟩

theorem htg (k : Nat) : Cn (tgP k) ∧ tgT k = unpack 42 6 (tgP k) := tgK_eq hG k

theorem invOK_of {x xi : Nat} (cx : Cn x) (ci : Cn xi) (e : pcomp 42 6 (mask 6) x xi = pidn 42 6) :
    invOK (unpack 42 6 x) = true := by
  unfold invOK
  rw [invTab_eq_of_pcomp cx ci e, size_unpack, comp_inv_of_pcomp cx ci e, beq_self_eq_true,
    beq_self_eq_true]
  rfl

theorem borel_true : borelOK = true := by
  have hk := k22204
  unfold borelK at hk
  rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at hk
  unfold borelOK
  dsimp only
  rw [rT.1, rB.1, size_pts, CFSG.KS.BfsReplay.allBelow_iff]
  intro i hi
  have h := CFSG.KS.Raw.Orb.allN_iff.1 hk i hi
  rw [CFSG.KS.PF.strictB_eqP] at h
  unfold borelPt at h
  have hx := rB.2.2.1 i hi
  rw [CFSG.KC.L34Inv.pts_get' hi]
  rcases CFSG.Sporadic.Co1.Module.Odd.orB73.1 h with h | h
  · rw [found_of_memL h]
    rfl
  · obtain ⟨a, h⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
    obtain ⟨b, c⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
    simp only [List.all_cons, List.all_nil, (htg 4).2, (htg 8).2, (htg 12).2,
      ncomm_of hx (htg 4).1 a, ncomm_of hx (htg 8).1 b, ncomm_of hx (htg 12).1 c, Bool.and_self,
      Bool.or_true]

theorem conj_pt {P : Nat → Nat} {k : Nat} {w : List Nat} (h : conjPt P (tgP 4) k w = true) :
    (found (indexOf (pts 42 6 960 P)) (pts 42 6 960 P) (wordTab w) && invOK (wordTab w) &&
      conjTab 42 (wordTab w) (invTab 42 (wordTab w)) (tgT k) == tgT 4) = true := by
  unfold conjPt at h
  rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at h
  obtain ⟨hm, h⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  obtain ⟨ci, h⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  obtain ⟨hinv, hz⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  obtain ⟨cx, ex⟩ := wordK_eq hG w
  have e := Nat.eq_of_beq_eq_true hinv
  obtain ⟨ck, ek⟩ := htg k
  obtain ⟨c4, e4⟩ := htg 4
  rw [ex, found_of_memL hm, invOK_of cx ci e, Bool.true_and, Bool.true_and]
  unfold conjTab
  rw [invTab_eq_of_pcomp cx ci e, ek, e4, CFSG.KD.LQT.HO.comp_unp cx ck, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cx ck) ci,
    beq_unpack (canonK_pcomp (canonK_pcomp cx ck) ci) c4]
  exact hz

theorem conj_true : conjOK = true := by
  have hk := k22205
  rw [CFSG.KS.PF.strictB_eqP] at hk
  unfold conjK at hk
  obtain ⟨h1, h2⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  unfold conjOK
  dsimp only
  rw [r1.1, r2.1, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun d hd => conj_pt (List.all_eq_true.1 h1 d hd),
    fun d hd => conj_pt (List.all_eq_true.1 h2 d hd)⟩

theorem hx7 : Cn x7P ∧ x7T = unpack 42 6 x7P := by
  refine ⟨canonK_pcomp (cnG (by decide)) (cnG (by decide)), ?_⟩
  unfold x7T x7P
  rw [e1, e2, CFSG.KD.LQT.HO.comp_unp (cnG (by decide)) (cnG (by decide))]

theorem hpow : ∀ k, Cn (ppowK x7P k) ∧ x7Pow x7T k = unpack 42 6 (ppowK x7P k) :=
  ppowK_spec hx7.1 (x7Pow x7T) rfl fun k => by
    rw [← hx7.2]
    rfl

theorem frob_true : noFrobOK = true := by
  have hk := k22214
  unfold frobK at hk
  rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at hk
  obtain ⟨h7, h⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨hne, hs⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  unfold frobScan at hs
  unfold noFrobOK noFrobOrbit
  rw [hO0.1]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [(hpow 7).2, idTab42, beq_unpack (hpow 7).1 cn_pidn]
    exact h7
  · rw [hx7.2, idTab42]
    exact nbeq_of hx7.1 cn_pidn hne
  · refine pts_all fun i hi => ?_
    have cu := pinO0.canon i hi
    have h := CFSG.KS.Raw.Orb.allN_iff.1 hs i hi
    rw [CFSG.KS.PF.strictB_eqP] at h
    unfold frobPt at h
    rw [(hpow 6).2, hx7.2, CFSG.KD.LQT.HO.comp_unp hx7.1 cu, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp hx7.1 cu) (hpow 6).1]
    exact ncomm_of cu (canonK_pcomp (canonK_pcomp hx7.1 cu) (hpow 6).1) h

theorem gu_true : CFSG.ComponentClassification.SolMax.L34Graph.l34GraphUnitaryCheck = true := by
  have hk := k23331
  unfold guK at hk
  rw [CFSG.KS.PF.strictB_eqP] at hk
  have cr : Cn (RP 2) := cnRP (by decide)
  have cc := CertificateChecks.KernelLC.L34Scan.canonC.2.2
  unfold CFSG.ComponentClassification.SolMax.L34Graph.l34GraphUnitaryCheck
  dsimp only
  rw [hS.1, hO3.1, cent3, r3_eq]
  refine L34Graph.all_pts_toList fun i hi => ?_
  have cu := pinO3.canon i hi
  have h := CFSG.KS.Raw.Orb.allN_iff.1 hk i hi
  rw [CFSG.KS.PF.strictB_eqP] at h
  unfold guPt at h
  rw [Bool.or_eq_true]
  rcases CFSG.Sporadic.Co1.Module.Odd.orB73.1 h with h | h
  · exact Or.inl (ncomm_of cu cr h)
  · refine Or.inr (L34Graph.all_pts_toList fun a ha => pts_toList_any ?_)
    have h' := CFSG.KS.Raw.Orb.allN_iff.1 h a ha
    rw [CFSG.KS.PF.strictB_eqP] at h'
    unfold guInner at h'
    obtain ⟨b, hb, hf⟩ := L34Fix.exists_of_notB_allN h'
    rw [CFSG.KS.PF.strictB_eqP] at hf
    refine ⟨b, hb, ?_⟩
    have cs := cc a ha
    have cx := cc b hb
    rw [CFSG.KD.LQT.HO.comp_unp cu cx, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cu cx) cu,
      CFSG.KD.LQT.HO.comp_unp (canonK_pcomp (canonK_pcomp cu cx) cu) cs, CFSG.KD.LQT.HO.comp_unp cs cx,
      beq_unpack (canonK_pcomp (canonK_pcomp (canonK_pcomp cu cx) cu) cs) (canonK_pcomp cs cx), hf]
    rfl

theorem quat_true : quatOK = true := by
  have hk := k22202q
  rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at hk
  unfold quatK at hk
  obtain ⟨h1, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h2, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h3, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h4, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h5, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h6, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h7, hk⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨h8, h9⟩ := CFSG.KC.SortTree.andB_true_iff.1 hk
  obtain ⟨ca, ea⟩ := htg 35
  obtain ⟨cb, eb⟩ := htg 38
  obtain ⟨cc, ec⟩ := htg 4
  unfold quatOK
  rw [ea, eb, ec, idTab42, CFSG.KD.LQT.HO.comp_unp ca ca, CFSG.KD.LQT.HO.comp_unp cb cb, CFSG.KD.LQT.HO.comp_unp cc cc,
    CFSG.KD.LQT.HO.comp_unp ca cb, CFSG.KD.LQT.HO.comp_unp cb cc, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cb cc) ca,
    CFSG.KD.LQT.HO.comp_unp cc ca]
  rw [beq_unpack (canonK_pcomp ca ca) cc, beq_unpack (canonK_pcomp cb cb) cc,
    beq_unpack (canonK_pcomp cc cc) cn_pidn, beq_unpack cc cn_pidn,
    beq_unpack (canonK_pcomp ca cb) (canonK_pcomp (canonK_pcomp cb cc) ca), beq_unpack cb cn_pidn,
    beq_unpack cb ca, beq_unpack cb cc, beq_unpack cb (canonK_pcomp cc ca)]
  rw [h1, h2, h3, CFSG.KC.U45.notB45.1 h4, h5, CFSG.KC.U45.notB45.1 h6, CFSG.KC.U45.notB45.1 h7, CFSG.KC.U45.notB45.1 h8, CFSG.KC.U45.notB45.1 h9]
  rfl

theorem sylWit_true : sylWitOK = true := by
  have hk := k22202s
  unfold sylK at hk
  rw [CFSG.KS.PF.strictB_eqP] at hk
  have cr4 : Cn (RP 3) := cnRP (by decide)
  unfold sylWitOK
  dsimp only
  rw [rB.1, CFSG.KS.BfsReplay.allBelow_iff]
  intro k hkl
  have hk' : k < 105 := hkl
  have h := CFSG.KS.Raw.Orb.allN_iff.1 hk k hk'
  have cy := canonY hk'
  obtain ⟨cyi, ey⟩ := CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kYI k hk')
  have hy : wordTab (wReps.getD k []) = unpack 42 6 (L34PR.Y k) := by
    rw [List.getD_eq_getElem _ _ hkl, ← wordTabs_getElem! wReps hkl]
    exact (gY.2 k hk').1
  have hyi : invTab 42 (wordTab (wReps.getD k [])) = unpack 42 6 (L34PR.YI k) := by
    rw [List.getD_eq_getElem _ _ hkl, ← wordTabs_getElem! wReps hkl,
      ← CFSG.map_get! (invTab 42) (by rw [gY.1]; exact hk')]
    exact invY.1 k hk'
  rw [Bool.or_eq_true]
  rcases CFSG.Sporadic.Co1.Module.Odd.orB73.1 h with h | h
  · left
    unfold notNormK at h
    rw [CFSG.KS.PF.strictB_eqP] at h
    obtain ⟨i, hi, hf⟩ := L34Fix.exists_of_notB_allN h
    have hni := L34RC.nf_of hf
    unfold r4NotNormalizes r4Conj
    dsimp only
    unfold conjTab
    rw [rT.1, hyi, hy, r4_eq, CFSG.KD.LQT.HO.comp_unp cyi cr4, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cyi cr4) cy,
      rT.2.2.2.1, MaxD2.anyBelow_iff]
    have cz := canonK_pcomp (canonK_pcomp cyi cr4) cy
    obtain ⟨ti, cti⟩ := rT.2.2.2.2 i hi
    refine ⟨i, hi, ?_⟩
    rw [ti, CFSG.KD.LQT.HO.comp_unp cz cti, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cz cti) cz]
    exact notIn_sound rfl (canonK_pcomp (canonK_pcomp cz cti) cz) rT.2.2.1 hni
  · right
    obtain ⟨e, he, hf⟩ := List.any_eq_true.1 h
    refine List.any_eq_true.2 ⟨e, he, ?_⟩
    obtain ⟨h1, h2⟩ := CFSG.KC.SortTree.andB_true_iff.1 hf
    unfold witPt at h2
    rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at h2
    obtain ⟨hcomm, h2⟩ := CFSG.KC.SortTree.andB_true_iff.1 h2
    obtain ⟨ci, h2⟩ := CFSG.KC.SortTree.andB_true_iff.1 h2
    obtain ⟨hinv, hm⟩ := CFSG.KC.SortTree.andB_true_iff.1 h2
    have einv := Nat.eq_of_beq_eq_true hinv
    obtain ⟨cc, ec⟩ := wordK_eq hG e.2
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Nat.eq_of_beq_eq_true h1]
      exact beq_self_eq_true k
    · rw [ec, r4_eq]
      exact beq_iff_eq.2 ((commPt_iff cc cr4).1 hcomm)
    · rw [ec]
      exact invOK_of cc ci einv
    · rw [ec, invTab_eq_of_pcomp cc ci einv, hy, CFSG.KD.LQT.HO.comp_unp ci cy]
      exact found_of_memL hm

theorem local_true : localOK = true := by
  unfold localOK
  rw [quat_true, sylWit_true]
  rfl

end CertificateChecks.KernelLC.L34T1

end
