module

public import Certificates.Kernel.LocalComp.L34Para.Chk
public import Certificates.Kernel.LocalComp.L34Cert
public import CFSG.Certificates.Kernel.L34DWordSound
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsParabolicFacts
import CFSG.Certificates.Kernel.L34KSnd.Tab
import CFSG.Certificates.Kernel.Spor.RawOrbEval
import CFSG.Init.Data.Nat.Basic
import CFSG.Shared.Certificates.Kernel.Spor.RawSiftK

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelLC.L34Para

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.PEnum CFSG.KC.BfsPin CFSG.KC.L34K
open CFSG.KC.L34KSnd CFSG.KC.L34Scan CFSG.KC.L34Two CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four CFSG.ComponentClassification.GrSLit.L34Facts
open CertificateChecks.KernelLC.L34Cert
open CFSG.KLie.CT (andB orB notB)

theorem memK_spec {N x : Nat} {T : Nat → Nat} (h : memK N T x = true) : ∃ q < N, T q = x := by
  obtain ⟨q, hq, h'⟩ := L34Fix.exists_of_notB_allN h
  refine ⟨q, hq, Nat.eq_of_beq_eq_true ?_⟩
  cases e : Nat.beq (T q) x
  · rw [e] at h'
    exact absurd h' (by decide)
  · rfl

theorem yGen_facts : szOK 42 6 = true ∧ canonK 42 6 (mask 6) (42 * 6) (pidn 42 6) = true ∧
    ∀ l < 3, genT l = unpack 42 6 (L34PR.Y (Nat.succ l)) ∧
      canonK 42 6 (mask 6) (42 * 6) (L34PR.Y (Nat.succ l)) = true := by
  have h := kYGen
  simp only [bAnd_iff] at h
  refine ⟨h.1, h.2.1, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 (CFSG.KS.allN_spec h.2.2 l hl)
  exact ⟨unpack_eq_of_bindArrK h1, h2⟩

theorem foldl_genT (ls : List Nat) (hls : ∀ l ∈ ls, l < 3) {a : Nat}
    (ha : canonK 42 6 (mask 6) (42 * 6) a = true) :
    ls.foldl (fun t j => comp 42 t (genT j)) (unpack 42 6 a) = unpack 42 6 (yFold a ls) ∧
      canonK 42 6 (mask 6) (42 * 6) (yFold a ls) = true := by
  induction ls generalizing a with
  | nil => exact ⟨rfl, ha⟩
  | cons l ls ih =>
    have hl := yGen_facts.2.2 l (hls l (List.mem_cons_self ..))
    have e : yFold a (l :: ls) = yFold (pcomp 42 6 (mask 6) a (L34PR.Y (Nat.succ l))) ls := by
      unfold yFold
      rw [List.foldl_cons]
      cases a <;> rfl
    rw [List.foldl_cons, hl.1, CFSG.KD.LQT.HO.comp_unp ha hl.2, e]
    exact ih (fun j hj => hls j (List.mem_cons_of_mem _ hj)) (canonK_pcomp ha hl.2)

theorem gensOK_of_wordsPK {ws : List (List Nat)} {k : Nat} {G : Nat → Nat}
    (h : wordsPK ws k G = true) : GensOK 42 6 k G (wordTabs ws) := by
  unfold wordsPK at h
  obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 h
  have hk : ws.length = k := Nat.eq_of_beq_eq_true h1
  refine ⟨by rw [size_wordTabs, hk], fun j hj => ?_⟩
  obtain ⟨hl, hv⟩ := (bAnd_iff _ _).1 (CFSG.KS.allN_spec h2 j hj)
  have hj' : j < ws.length := by rw [hk]; exact hj
  rw [List.getD_eq_getElem _ _ hj'] at hl hv
  rw [List.all_eq_true] at hl
  have hf := foldl_genT ws[j] (fun l hl' => CFSG.lt_of_blt (hl l hl')) yGen_facts.2.1
  rw [wordTabs_getElem! ws hj', Nat.eq_of_beq_eq_true hv, wordTab, PEnum.idTab_unpack yGen_facts.1]
  exact hf

theorem recG_of {k cnt : Nat} {gens : Array Tab} {G GI T PL POS SRT SRI : Nat → Nat}
    (hg : GensOK 42 6 k G gens) (hd : penumHdK (pidn 42 6) cnt cnt T PL = true)
    (hs : penumSlK 42 6 (mask 6) (42 * 6) false G GI k cnt T PL POS SRT SRI 0 cnt = true) :
    (enumBFS 42 gens cnt).tabs = pts 42 6 cnt T ∧ enumOK 42 gens (enumBFS 42 gens cnt) = true ∧
      (∀ i < cnt, canonK 42 6 (mask 6) (42 * 6) (T i) = true) ∧ GensOK 42 6 k G gens := by
  have hp : ∀ i < cnt, penumPtK 42 6 (mask 6) (42 * 6) false G GI k cnt T PL POS SRT SRI i =
      true := fun i hi => penumSl_spec hs i (Nat.zero_le _) (by omega) hi
  have h := penumK_left_sound hsz42 hg hd hp
  rw [h.1]
  exact ⟨rfl, h.2, fun i hi => penumPt_canon (hp i hi), hg⟩

theorem rec_of {k cnt : Nat} {gens : Array Tab} {G GI T PL POS SRT SRI : Nat → Nat}
    (hg : gensK gens 42 6 k G = true) (hd : penumHdK (pidn 42 6) cnt cnt T PL = true)
    (hs : penumSlK 42 6 (mask 6) (42 * 6) false G GI k cnt T PL POS SRT SRI 0 cnt = true) :
    (enumBFS 42 gens cnt).tabs = pts 42 6 cnt T ∧ enumOK 42 gens (enumBFS 42 gens cnt) = true ∧
      (∀ i < cnt, canonK 42 6 (mask 6) (42 * 6) (T i) = true) ∧ GensOK 42 6 k G gens :=
  recG_of (gensOK_of hg) hd hs

theorem rT : (enumBFS 42 (wordTabs wT₀) 64).tabs = pts 42 6 64 L34PT.T ∧
    enumOK 42 (wordTabs wT₀) (enumBFS 42 (wordTabs wT₀) 64) = true ∧
    (∀ i < 64, canonK 42 6 (mask 6) (42 * 6) (L34PT.T i) = true) ∧
    GensOK 42 6 4 L34PT.G (wordTabs wT₀) :=
  recG_of (gensOK_of_wordsPK kT_gens) kT_hd kT_sl

theorem rB : (enumBFS 42 (wordTabs wB₀) 192).tabs = pts 42 6 192 L34PB.T ∧
    enumOK 42 (wordTabs wB₀) (enumBFS 42 (wordTabs wB₀) 192) = true ∧
    (∀ i < 192, canonK 42 6 (mask 6) (42 * 6) (L34PB.T i) = true) ∧
    GensOK 42 6 3 L34PB.G (wordTabs wB₀) :=
  recG_of (gensOK_of_wordsPK kB_gens) kB_hd kB_sl

theorem r1 : (enumBFS 42 (wordTabs wP₁) 960).tabs = pts 42 6 960 L34P1.T ∧
    enumOK 42 (wordTabs wP₁) (enumBFS 42 (wordTabs wP₁) 960) = true ∧
    (∀ i < 960, canonK 42 6 (mask 6) (42 * 6) (L34P1.T i) = true) ∧
    GensOK 42 6 3 L34P1.G (wordTabs wP₁) :=
  recG_of (gensOK_of_wordsPK kP1_gens) kP1_hd kP1_sl

theorem r2 : (enumBFS 42 (wordTabs wP₂) 960).tabs = pts 42 6 960 L34P2.T ∧
    enumOK 42 (wordTabs wP₂) (enumBFS 42 (wordTabs wP₂) 960) = true ∧
    (∀ i < 960, canonK 42 6 (mask 6) (42 * 6) (L34P2.T i) = true) ∧
    GensOK 42 6 3 L34P2.G (wordTabs wP₂) :=
  recG_of (gensOK_of_wordsPK kP2_gens) kP2_hd kP2_sl

theorem gY : GensOK 42 6 105 L34PR.Y (wordTabs wReps) := gensOK_of_wordsPK kY

theorem canonY {k : Nat} (hk : k < 105) : canonK 42 6 (mask 6) (42 * 6) (L34PR.Y k) = true :=
  (gY.2 k hk).2

theorem invY : (∀ k < 105, ((wordTabs wReps).map (invTab 42))[k]! = unpack 42 6 (L34PR.YI k)) ∧
    invsOK 42 (wordTabs wReps) ((wordTabs wReps).map (invTab 42)) = true :=
  invsOK_of_pcomp gY.1 (fun k hk => (gY.2 k hk).1) fun k hk => by
    obtain ⟨c, e⟩ := CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kYI k hk)
    exact ⟨canonY hk, c, Nat.eq_of_beq_eq_true e⟩

theorem invB : (∀ j < 3, ((wordTabs wB₀).map (invTab 42))[j]! = unpack 42 6 (bInv j)) ∧
    invsOK 42 (wordTabs wB₀) ((wordTabs wB₀).map (invTab 42)) = true :=
  invsOK_of_pcomp rB.2.2.2.1 (fun j hj => (rB.2.2.2.2 j hj).1) fun j hj => by
    obtain ⟨c, e⟩ := CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kBI j hj)
    exact ⟨(rB.2.2.2.2 j hj).2, c, Nat.eq_of_beq_eq_true e⟩

theorem found_of {N x : Nat} {T : Nat → Nat} (h : memK N T x = true) :
    found (indexOf (pts 42 6 N T)) (pts 42 6 N T) (unpack 42 6 x) = true := by
  obtain ⟨q, hq, e⟩ := memK_spec h
  exact found_pts hq e

theorem normal_ok : normalOK 42 (enumBFS 42 (wordTabs wT₀) 64).tabs (wordTabs wB₀)
    ((wordTabs wB₀).map (invTab 42)) (wordTabs wT₀) = true := by
  unfold normalOK
  dsimp only
  rw [rT.1, Bool.and_eq_true, BfsReplay.allBelow_iff]
  refine ⟨invB.2, fun j hj => ?_⟩
  rw [BfsReplay.allBelow_iff]
  intro i hi
  rw [rB.2.2.2.1] at hj
  rw [rT.2.2.2.1] at hi
  obtain ⟨m1, m2⟩ := CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec (CFSG.KS.allN_spec kNorm j hj) i hi)
  obtain ⟨bj, cbj⟩ := rB.2.2.2.2 j hj
  obtain ⟨ti, cti⟩ := rT.2.2.2.2 i hi
  have cbi := (CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kBI j hj)).1
  rw [Bool.and_eq_true]
  unfold conjTab
  rw [bj, ti, invB.1 j hj, CFSG.KD.LQT.HO.comp_unp cbj cti, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cbj cti) cbi,
    CFSG.KD.LQT.HO.comp_unp cbi cti, CFSG.KD.LQT.HO.comp_unp (canonK_pcomp cbi cti) cbj]
  exact ⟨found_of m1, found_of m2⟩

theorem inP_ok : ∀ j < (wordTabs wB₀).size,
    found (indexOf (enumBFS 42 (wordTabs wP₁) 960).tabs) (enumBFS 42 (wordTabs wP₁) 960).tabs
      (wordTabs wB₀)[j]! = true ∧
    found (indexOf (enumBFS 42 (wordTabs wP₂) 960).tabs) (enumBFS 42 (wordTabs wP₂) 960).tabs
      (wordTabs wB₀)[j]! = true := by
  intro j hj
  rw [rB.2.2.2.1] at hj
  obtain ⟨m1, m2⟩ := CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kInP j hj)
  rw [r1.1, r2.1, (rB.2.2.2.2 j hj).1]
  exact ⟨found_of m1, found_of m2⟩

theorem cosets_ok : ∀ i < (enumBFS 42 gensS 20160).tabs.size, ∃ k < (wordTabs wReps).size,
    found (indexOf (enumBFS 42 (wordTabs wB₀) 192).tabs) (enumBFS 42 (wordTabs wB₀) 192).tabs
      (comp 42 ((wordTabs wReps).map (invTab 42))[k]! (enumBFS 42 gensS 20160).tabs[i]!) =
        true := by
  intro i hi
  rw [hS.1, size_pts] at hi
  have h := CFSG.KS.allN_spec kCos i hi
  simp only [CFSG.KS.PF.strictB_eqP] at h
  obtain ⟨hk, h⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  obtain ⟨hq, he⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  have hk' := CFSG.lt_of_blt hk
  refine ⟨Nat.land (L34PC.C i) 255, by rw [gY.1]; exact hk', ?_⟩
  have cyi := (CFSG.KC.SortTree.andB_true_iff.1 (CFSG.KS.allN_spec kYI _ hk')).1
  rw [rB.1, hS.1, invY.1 _ hk', CFSG.KC.L34Inv.pts_get' hi, CFSG.KD.LQT.HO.comp_unp cyi (pinS.canon i hi)]
  exact found_pts (CFSG.lt_of_blt hq) (Nat.eq_of_beq_eq_true he)

theorem letters {k : Nat} (hk : k < 105) : ∀ a < 4,
    canonK 42 6 (mask 6) (42 * 6) (L34PW.A k a) = true ∧
      ∃ x ∈ Subgroup.closure (wordSet (wB₀ ++ [wReps.getD k []])),
        TabRep (unpack 42 6 (L34PW.A k a)) x := by
  intro a ha
  have hlen : wB₀.length = 3 := rfl
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have e : L34PW.A k a = L34PB.G a := by
      unfold L34PW.A
      have hb : Nat.blt a 3 = true := Nat.ble_eq_true_of_le h3
      rw [hb]
    rw [e]
    obtain ⟨bj, cbj⟩ := rB.2.2.2.2 a h3
    refine ⟨cbj, wordPerm wB₀[a], Subgroup.subset_closure
      ⟨wB₀[a], List.mem_append_left _ (List.getElem_mem _), rfl⟩, ?_⟩
    rw [← bj]
    exact tabRep_wordTabs wB₀ (by rw [hlen]; exact h3)
  · have e : L34PW.A k a = L34PR.Y k := by
      unfold L34PW.A
      have : Nat.blt a 3 = false := by
        cases hb : Nat.blt a 3
        · rfl
        · exact absurd (CFSG.lt_of_blt hb) (by omega)
      rw [this]
    rw [e]
    have hkl : k < wReps.length := hk
    refine ⟨canonY hk, wordPerm (wReps.getD k []), Subgroup.subset_closure
      ⟨wReps.getD k [], List.mem_append_right _ (List.mem_singleton_self _), rfl⟩, ?_⟩
    rw [← (gY.2 k hk).1, List.getD_eq_getElem _ _ hkl]
    exact tabRep_wordTabs wReps hkl

theorem gen_S {k e : Nat} (hk : k < 105) (he : e < 96) (hwk : L34PW.WL.getD (4 * e) 0 = k) :
    Subgroup.closure (wordSet (wB₀ ++ [wReps.getD k []])) = S := by
  have h := CFSG.KS.allN_spec kWords e he
  simp only [CFSG.KS.PF.strictB_eqP] at h
  have e4 : Nat.mul 4 e = 4 * e := rfl
  rw [e4, hwk] at h
  obtain ⟨-, hw⟩ := CFSG.KC.SortTree.andB_true_iff.1 h
  refine le_antisymm (closure_wordSet_le _) ?_
  have hSdef : S = Subgroup.closure {g₁, g₂, g₃} := rfl
  rw [hSdef, Subgroup.closure_le]
  intro a ha
  obtain ⟨i, hi, hia⟩ := gensS_cover a ha
  have hi3 : i < 3 := hi
  rw [bindS.2 i hi3] at hia
  exact mem_of_dwordK (m := 4) (by decide) (letters hk) hia (CFSG.KS.allN_spec hw i hi3)

theorem reps_ok : ∀ k < wReps.length,
    wordPerm (wReps.getD k []) ∈ Subgroup.closure (wordSet wP₁) ∨
      wordPerm (wReps.getD k []) ∈ Subgroup.closure (wordSet wP₂) ∨
      Subgroup.closure (wordSet (wB₀ ++ [wReps.getD k []])) = S := by
  intro k hkl
  have hk : k < 105 := hkl
  have hy : TabRep (unpack 42 6 (L34PR.Y k)) (wordPerm (wReps.getD k [])) := by
    rw [← (gY.2 k hk).1, List.getD_eq_getElem _ _ hkl]
    exact tabRep_wordTabs wReps hkl
  have h := CFSG.KS.allN_spec kReps k hk
  rw [CFSG.Sporadic.Co1.Module.Odd.orB73, CFSG.Sporadic.Co1.Module.Odd.orB73] at h
  rcases h with h | h | h
  · left
    have hE := enumerates_wordClosure r1.2.1
    rw [r1.1] at hE
    exact mem_of_found_enum hE hy (found_of h)
  · right
    left
    have hE := enumerates_wordClosure r2.2.1
    rw [r2.1] at hE
    exact mem_of_found_enum hE hy (found_of h)
  · right
    right
    obtain ⟨e, he, he'⟩ := L34Fix.exists_of_notB_allN h
    have hb : Nat.beq (L34PW.WL.getD (Nat.mul 4 e) 0) k = true := by
      cases hb : Nat.beq (L34PW.WL.getD (Nat.mul 4 e) 0) k
      · rw [hb] at he'
        exact absurd he' (by decide)
      · rfl
    exact gen_S hk he (Nat.eq_of_beq_eq_true hb)

end CertificateChecks.KernelLC.L34Para

end
