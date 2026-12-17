module

public import CFSG.HardMathSupport.Solomon.Coordinator.B3Spor3Kit
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Sporadic.Schreier.PairHSCert
import Certificates.Kernel.B3S3.HSFacts
public import Certificates.Data.B3Spor3.HS
public meta import Certificates.Data.B3Spor3.HS
import CFSG.Shared.Mathlib.Data.Nat.Factorization.Defs

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Solomon.Coordinator.B3S3

open Subgroup CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates
  CFSG.Certificates.Native CFSG.Monster.B.Mathieu CFSG.Monster.B.Fischer CFSG.RankThree.Native
  CFSG.RankThree.PartOne CFSG.RankThree.PartTwo.KFacts.K426

variable {n : ℕ}

private theorem critOK_sound_bot {gs : Array (Array ℕ)} {ps : List ℕ} {c : ArrCert}
    (hps : ∀ q ∈ ps, q < n) (hE : enumOK n gs ps c = true) {N : ℕ}
    (hN : Nat.card (closure (permsA n gs)) = N) {cr : Crit} (h : critOK n c.pts N cr = true)
    (hm : cr.mode ≠ 0) :
    CFSG.Open.GLAPPrimeCoreOf 3 (closure (permsA n gs)) = ⊥ := by
  unfold critOK at h
  split_ifs at h with hm0
  · exact absurd (beq_iff_eq.1 hm0) hm
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact gLAPPrimeCoreOf_three_eq_bot_of_conj_product (convProdOK_sound hps hE h1 hN h2)

private theorem caseOK_sound_bot {D : Data} {k : Case} {x : Array ℕ} {A B : Equiv.Perm (Fin D.n)}
    (hA : Rep D.n D.A A) (hB : Rep D.n D.B B) (h : caseOK D k x = true) (hm : k.crit.mode ≠ 0) :
    permOfArr D.n x ^ 3 = 1 ∧
      CFSG.Open.GLAPPrimeCoreOf 3 (centralizer {permOfArr D.n x} ⊓ closure {A, B}) = ⊥ := by
  have hx : Rep D.n x (permOfArr D.n x) := rep_of_validA (caseOK_valid h)
  unfold caseOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hchain⟩, hnd⟩, hlt⟩, hn1⟩, hk2⟩, hcent⟩, hcube⟩, hcrit⟩ := h
  obtain ⟨bs, hbs, hbsm⟩ := exists_fin_list (n := D.n) k.base.toList hlt hnd
  have hbase : (bs.map Fin.val).toArray = k.base := by rw [hbsm]
  have hchain' : caseChainOK2P D.n k.S (bs.map Fin.val).toArray k.W D.A D.B = true := by
    rw [hbase]; exact hchain
  have hcent' : centOKP 3 D.n k.S (bs.map Fin.val).toArray x k.rels k.gens k.base.toList
      (enumBfs D.n k.gens k.base.toList (k.card + 1)) k.card = true := by
    rw [hbase]; exact hcent
  obtain ⟨hC, hCcard⟩ := case_centralizer2P (p := 3) hn1 hk2 hbs hA hB hchain' hx hlt hcent'
  refine ⟨(eqA_iff (rep_powArr hx 3) rep_idA).1 hcube, ?_⟩
  rw [← hC]
  exact critOK_sound_bot hlt (centOKP_enum hcent') hCcard hcrit hm

private theorem check_sound_bot (D : Data) {A B : Equiv.Perm (Fin D.n)} (hA : Rep D.n D.A A)
    (hB : Rep D.n D.B B) (h : check D = true)
    (hm : ∀ c < D.cases.size, D.cases[c]!.crit.mode ≠ 0) :
    ∀ x ∈ closure {A, B}, orderOf x = 3 →
      CFSG.Open.GLAPPrimeCoreOf 3 (centralizer {x} ⊓ closure {A, B}) = ⊥ := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hprod⟩, hord⟩, hm3⟩, hN3⟩, hlines⟩, hsift⟩, htrans⟩, hrec⟩, hsz⟩,
    hcases⟩ := h
  have hc0 := allLt_spec hcases hpos
  obtain ⟨bs, hbs, hbsm, hn1, hk2, hlt, hchain⟩ := caseOK_chain hc0
  have hbase : (bs.map Fin.val).toArray = D.cases[0]!.base := by rw [hbsm]
  have hchain' : caseChainOK2P D.n D.cases[0]!.S (bs.map Fin.val).toArray D.cases[0]!.W D.A D.B
      = true := by rw [hbase]; exact hchain
  have hmemP : ∀ {g : Array ℕ} {G : Equiv.Perm (Fin D.n)}, Rep D.n g G →
      siftA D.n (rawLevels D.n D.cases[0]!.S D.cases[0]!.base) D.cases[0]!.base 0 g = true →
      G ∈ closure {A, B} := by
    intro g G hG hs
    refine mem_closure_two_of_siftG hn1 hk2 hbs hA hB hchain' hG ?_
    rw [hbase]; exact hs
  have hcardP : Nat.card (closure {A, B}) = D.ord := by
    rw [card_closure_two_of_chainOK hn1 hk2 hbs hA hB hchain', hbase, hprod]
  have hfac : (Nat.card (closure {A, B})).factorization 3 = D.k3 := by
    rw [hcardP, hord]
    exact factorization_pow_mul Nat.prime_three (fun hd => hm3 (Nat.mod_eq_zero_of_dvd hd))
  have hQcard : Nat.card (closure (permsA D.n D.QGens)) = D.N3 := linesOK3_card hlt hlines
  have hQP : closure (permsA D.n D.QGens) ≤ closure {A, B} := by
    rw [closure_le]
    rintro _ ⟨l, hl, rfl⟩
    exact hmemP (rep_of_validA (enumOK_gens_valid (linesOK3_parts hlines).1 hl))
      (allLt_spec hsift hl)
  have hQ : Nat.card (closure (permsA D.n D.QGens)) =
      3 ^ (Nat.card (closure {A, B})).factorization 3 := by
    rw [hQcard, hfac, hN3]
  have hcaseX : ∀ c < D.cases.size, validA D.n D.caseX[c]! = true := fun c hc =>
    caseOK_valid (allLt_spec hcases hc)
  have hrec' : ∀ j < D.lines.size, D.recs.getD j 0 < D.cases.size := fun j hj =>
    of_decide_eq_true (allLt_spec hrec hj)
  intro x hxP hxo
  obtain ⟨k, hk, j, hj, e, he, rfl⟩ := exists_conj_rep (r := D.lines.size) hQP hQ
    (fun j => permOfArr D.n D.lines[j]!) (fun c => permOfArr D.n D.caseX[c]!)
    (fun j => permOfArr D.n D.trans[j]!) (fun j => D.recs.getD j 0)
    (fun g hg hg3 => linesOK3_spec hlt hlines hg hg3)
    (fun j hj => transOK2_spec hmemP (fun j hj => hcaseX _ (hrec' j hj))
      (fun j hj => (linesOK3_line hlines hj).1) htrans hj) hxP hxo
  have hcj := hrec' j hj
  obtain ⟨hX3, hphi⟩ := caseOK_sound_bot hA hB (allLt_spec hcases hcj) (hm _ hcj)
  exact core_conj_class_bot hX3 hk he hphi

end CFSG.HardMathSupport.Solomon.Coordinator.B3S3

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.HSAux

open CFSG.HardMathSupport.Solomon.Coordinator.B3S3 CFSG.Sporadic.Schreier

theorem gLAPPrimeCoreOf_hs_three :
    ∀ x ∈ hsP, orderOf x = 3 →
      CFSG.Open.GLAPPrimeCoreOf 3
        (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 3850))) ⊓ hsP) = ⊥ := by
  have h := CertificateChecks.KernelB3S3.HS.hs_ok
  obtain ⟨hvA, hvB⟩ := check_valid h
  exact CFSG.HardMathSupport.Solomon.Coordinator.B3S3.check_sound_bot hsS3Data
    (CFSG.RankThree.Native.rep_of_validA hvA) (CFSG.RankThree.Native.rep_of_validA hvB) h
    (by decide)

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.HSAux
