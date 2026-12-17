module

public import Certificates.Data.Kernel.L34Field
public import CFSG.Certificates.Kernel.L34W.Tab42Sound
public import CFSG.Certificates.Kernel.L34KSound
import CFSG.Certificates.Kernel.L34KeySound
import CFSG.Certificates.Kernel.L34ScanSound
import CFSG.Certificates.Kernel.Spor.RawOrbEval

public section

namespace CFSG.KC.L34Field

open CFSG.KC.Enum CFSG.KS CFSG.KS.Prim CFSG.KS.Raw CFSG.KC.BfsPin CFSG.KC.L34K CFSG.KC.L34KSnd
open CFSG.KC.L34Scan CFSG.KC.L34W CFSG.KC.L34Key CFSG.PSL3Four.Native
open CFSG.ComponentClassification.GrSLit.L34Facts
open CFSG.KLie.CT (andB orB notB)

variable {G : Nat → Nat}

theorem cp {p q : Nat} (hp : Cn p) (hq : Cn q) : Cn (pcomp 42 6 (mask 6) p q) :=
  CFSG.KC.BfsPin.canonK_pcomp hp hq

theorem wK_eq (hG : GensG G) (w : List Nat) : Cn (wK G w) ∧ wordTab w = unpack 42 6 (wK G w) := by
  unfold wordTab wK
  rw [idTab42]
  exact pword_spec (gS G) genT w _ cn_pidn fun j _ => genT_gS hG j

theorem found_of_notIn {N x : Nat} {T : Nat → Nat} (h : CFSG.KLie.CT.notB (notInK N T x) = true) :
    found (indexOf (pts 42 6 N T)) (pts 42 6 N T) (unpack 42 6 x) = true := by
  rw [U45.notB45] at h
  unfold notInK at h
  rw [CFSG.KS.PF.strictB_eqP] at h
  have h' : CFSG.KLie.CT.notB (allN N fun i => CFSG.KLie.CT.notB (Nat.beq (T i) x)) = true := by rw [h]; rfl
  obtain ⟨q, hq, e⟩ := CertificateChecks.KernelLC.L34Fix.exists_of_notB_allN h'
  exact found_pts hq (Nat.eq_of_beq_eq_true (CertificateChecks.KernelLC.L34RC.nf_of e))

theorem syl2WitOK_of {TT TG BT Y YI : Nat → Nat} {r : Nat} (hG : GensG G)
    (hr2 : r₂T = unpack 42 6 r) (hr : Cn r)
    (hET : (enumBFS 42 (wordTabs wT₀) 64).tabs = pts 42 6 64 TT) (hTT : ∀ q < 64, Cn (TT q))
    (hTG : (wordTabs wT₀).size = 4 ∧ ∀ i < 4, (wordTabs wT₀)[i]! = unpack 42 6 (TG i) ∧ Cn (TG i))
    (hEB : (enumBFS 42 (wordTabs wB₀) 192).tabs = pts 42 6 192 BT)
    (hY : ∀ k < 105, wordTab (wReps.getD k []) = unpack 42 6 (Y k) ∧ Cn (Y k))
    (hYI : ∀ k < 105, invTab 42 (unpack 42 6 (Y k)) = unpack 42 6 (YI k) ∧ Cn (YI k))
    (h : syl2K G TT TG BT Y YI r = true) : syl2WitOK = true := by
  unfold syl2WitOK
  dsimp only
  rw [hEB, CFSG.KS.BfsReplay.allBelow_iff]
  intro k hk
  have hk' : k < 105 := hk
  obtain ⟨ey, cy⟩ := hY k hk'
  obtain ⟨eyi, cyi⟩ := hYI k hk'
  unfold syl2K at h
  rw [CFSG.KS.PF.strictB_eqP] at h
  have h' := CFSG.KS.Raw.Orb.allN_iff.1 h k hk'
  rw [CFSG.KS.PF.strictB_eqP] at h'
  rw [ey]
  rcases Sporadic.Co1.Module.Odd.orB73.1 h' with h1 | h1
  · rw [Bool.or_eq_true]
    left
    unfold r2NotNormalizes
    dsimp only
    rw [hET, MaxD2.anyBelow_iff, hTG.1]
    unfold nnK at h1
    rw [CFSG.KS.PF.strictB_eqP] at h1
    obtain ⟨i, hi, hi'⟩ := CertificateChecks.KernelLC.L34Fix.exists_of_notB_allN h1
    have hn := CertificateChecks.KernelLC.L34RC.nf_of hi'
    refine ⟨i, hi, ?_⟩
    obtain ⟨eg, cg⟩ := hTG.2 i hi
    have cz := cp (cp cyi hr) cy
    unfold r2Conj conjTab
    rw [eg, eyi, hr2, KD.LQT.HO.comp_unp cyi hr, KD.LQT.HO.comp_unp (cp cyi hr) cy, KD.LQT.HO.comp_unp cz cg,
      KD.LQT.HO.comp_unp (cp cz cg) cz]
    exact notIn_sound rfl (cp (cp cz cg) cz) hTT hn
  · rw [Bool.or_eq_true]
    right
    unfold witK at h1
    obtain ⟨e, he, hpe⟩ := List.any_eq_true.1 h1
    obtain ⟨b1, b2⟩ := SortTree.andB_true_iff.1 hpe
    rw [CFSG.KS.PF.strictB_eqP, CFSG.KS.PF.strictB_eqP] at b2
    obtain ⟨cc, ec⟩ := wK_eq hG e.2
    obtain ⟨cm, b3⟩ := SortTree.andB_true_iff.1 b2
    obtain ⟨cci, b4⟩ := SortTree.andB_true_iff.1 b3
    obtain ⟨ecc, b5⟩ := SortTree.andB_true_iff.1 b4
    have eci := Nat.eq_of_beq_eq_true ecc
    have hk1 : (e.1 == k) = true := by
      rw [beq_iff_eq]
      exact Nat.eq_of_beq_eq_true b1
    rw [List.any_eq_true]
    refine ⟨e, he, ?_⟩
    unfold invOK
    rw [ec, hr2, KD.LQT.HO.comp_unp cc hr, KD.LQT.HO.comp_unp hr cc, beq_unpack (cp cc hr) (cp hr cc),
      ← commPt_eq cc hr, cm, invTab_eq_of_pcomp cc cci eci, size_unpack,
      comp_inv_of_pcomp cc cci eci, KD.LQT.HO.comp_unp cci cy, found_of_notIn b5, hk1]
    simp only [beq_self_eq_true, Bool.and_self]

theorem fieldFreeOK_of {r : Nat} (hG : GensG G) (hr2 : r₂T = unpack 42 6 r) (hr : Cn r)
    (h : fieldK G r = true) : fieldFreeOK = true := by
  unfold fieldFreeOK
  rw [CFSG.KS.BfsReplay.allBelow_iff]
  intro k hk
  unfold fieldK at h
  simp only [CFSG.KS.PF.strictB_eqP] at h
  have h' := CFSG.KS.Raw.Orb.allN_iff.1 h k hk
  obtain ⟨ct, et⟩ := tgK_eq hG k
  unfold tgT
  rw [et, hr2, KD.LQT.HO.comp_unp hr ct, KD.LQT.HO.comp_unp (cp hr ct) hr, KD.LQT.HO.comp_unp (cp (cp hr ct) hr) ct,
    idTab42, beq_unpack (cp (cp (cp hr ct) hr) ct) cn_pidn]
  rcases Sporadic.Co1.Module.Odd.orB73.1 h' with h1 | h1
  · rw [U45.notB45] at h1
    rw [h1]
    rfl
  · obtain ⟨m, hm, hm'⟩ := CertificateChecks.KernelLC.L34Fix.exists_of_notB_allN h1
    have hA := CertificateChecks.KernelLC.L34RC.nf_of hm'
    obtain ⟨hA1, hA2⟩ := SortTree.andB_true_iff.1 hA
    obtain ⟨cui, eui⟩ := SortTree.andB_true_iff.1 hA1
    obtain ⟨cu, eu⟩ := tgK_eq hG m
    have eui' := Nat.eq_of_beq_eq_true eui
    rw [Bool.or_eq_true]
    right
    rw [MaxD2.anyBelow_iff]
    refine ⟨m, hm, ?_⟩
    obtain ⟨c0, e0⟩ := tgK_eq hG 0
    obtain ⟨c4, e4⟩ := tgK_eq hG 4
    obtain ⟨c8, e8⟩ := tgK_eq hG 8
    obtain ⟨c12, e12⟩ := tgK_eq hG 12
    have cX := cp (cp (cp cu hr) cui) hr
    unfold invOK
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [eu, e0, e4, e8, e12, invTab_eq_of_pcomp cu cui eui', size_unpack,
      comp_inv_of_pcomp cu cui eui', KD.LQT.HO.comp_unp cu hr, KD.LQT.HO.comp_unp (cp cu hr) cui,
      KD.LQT.HO.comp_unp (cp (cp cu hr) cui) hr, KD.LQT.HO.comp_unp cX c0, KD.LQT.HO.comp_unp cX c4,
      KD.LQT.HO.comp_unp cX c8, KD.LQT.HO.comp_unp cX c12, beq_unpack ct (cp cX c0), beq_unpack ct (cp cX c4),
      beq_unpack ct (cp cX c8), beq_unpack ct (cp cX c12)]
    simp only [HeAutK.oB_eq] at hA2
    simp only [beq_self_eq_true, Bool.true_and, hA2]

end CFSG.KC.L34Field

end
