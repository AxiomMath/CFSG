module

public import CFSG.Certificates.Kernel.ONOutK3.NodeSound
public import CFSG.Certificates.Kernel.Spor.Loops
public import Certificates.Data.Kernel.ONOutK3.F
import CFSG.Init.Data.Nat.Basic
import CFSG.Init.Prelude
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Certificates.Kernel.BenesSound
import CFSG.Certificates.Kernel.Spor.PackFld
import CFSG.Shared.Init.Prelude

public section

namespace CFSG.KS.ONK3

open CFSG.KC.Enum CFSG.KC.ONK3 CFSG.KS.Bfs3 CFSG.KS.BfsReplay
open CFSG.ComponentClassification.SolMax.ONOut

@[expose] noncomputable def TF (FL j : Nat) : Pt3 := (tA (fRec FL j), tB (fRec FL j), tC (fRec FL j))

@[expose] noncomputable def fStepK (G : Nat → Nat → Nat) (l : Nat) (t : Pt3) : Pt3 := map3 (fG G l) t

theorem key3_eq (a b c : Nat) : key3 a b c = a + 2 ^ 18 * b + 2 ^ 36 * c := by
  unfold key3
  change a + (b * 262144 + c * 68719476736) = _
  omega

theorem key3_inj {a b c r : Nat} (ha : a < 2 ^ 18) (hb : b < 2 ^ 18) (_hc : c < 2 ^ 18)
    (h : key3 a b c = tK r) : a = tA r ∧ b = tB r ∧ c = tC r := by
  rw [key3_eq, tK_eq] at h
  rw [tA_eq, tB_eq, tC_eq]
  omega

theorem key3_tK (r : Nat) : key3 (tA r) (tB r) (tC r) = tK r := by
  rw [key3_eq, tK_split]

theorem mapK_eq {g : Nat → Nat} {t r : Nat} (hA : g (tA t) < 2 ^ 18) (hB : g (tB t) < 2 ^ 18)
    (hC : g (tC t) < 2 ^ 18) (h : mapK g t = tK r) :
    g (tA t) = tA r ∧ g (tB t) = tB r ∧ g (tC t) = tC r :=
  key3_inj hA hB hC h

theorem NP_lt : NP < 2 ^ 18 := by decide

structure FAt (G : Nat → Nat → Nat) (FL FK j : Nat) : Prop where
  ltA : tA (fRec FL j) < NP
  ltB : tB (fRec FL j) < NP
  ltC : tC (fRec FL j) < NP
  close : ∀ l < 2, fClose G FL j (fRec FL j) l = true
  root : j = 0 → tK (fRec FL j) = BK ∧ fPar (fRec FL j) = 0 ∧ fLab (fRec FL j) = 0
  tree : j ≠ 0 → fPar (fRec FL j) < j ∧ fLab (fRec FL j) < 2 ∧
    fPos (fRec FL (fPar (fRec FL j))) (fLab (fRec FL j)) = j
  order : j ≠ 0 → j + 1 < 60 →
    lexB (fPar (fRec FL j)) (fLab (fRec FL j)) (fPar (fRec FL (j + 1))) (fLab (fRec FL (j + 1))) = true
  dist : ∀ i < j, tK (fRec FL i) ≠ tK (fRec FL j)
  fk : fld(FK, Nat.mul 54 j, M54) = tK (fRec FL j)
  fkz : fld(FK, Nat.mul 54 (Nat.add 60 j), M54) = mapK (G 0) (fRec FL j)
  noz : tK (fRec FL j) ≠ mapK (G 0) BK

theorem fAt_of {G : Nat → Nat → Nat} {FL FK j : Nat} (h : fNode G FL FK j = true) : FAt G FL FK j := by
  unfold fNode at h
  rw [PackFld.strictB_eqP] at h
  obtain ⟨hA, h⟩ := KC.Benes.andB_true h
  obtain ⟨hB, h⟩ := KC.Benes.andB_true h
  obtain ⟨hC, h⟩ := KC.Benes.andB_true h
  obtain ⟨c0, h⟩ := KC.Benes.andB_true h
  obtain ⟨c1, h⟩ := KC.Benes.andB_true h
  obtain ⟨ht, h⟩ := KC.Benes.andB_true h
  obtain ⟨ho, h⟩ := KC.Benes.andB_true h
  obtain ⟨hd, h⟩ := KC.Benes.andB_true h
  obtain ⟨k1, h⟩ := KC.Benes.andB_true h
  obtain ⟨k2, hz⟩ := KC.Benes.andB_true h
  refine ⟨lt_of_blt hA, lt_of_blt hB, lt_of_blt hC, fun l hl => ?_, fun e => ?_, fun e => ?_, fun e he => ?_,
    fun i hi e => ?_, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, fun e => ?_⟩
  · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> assumption
  · have h0 := (KC.Co2R3.Snd.bif_true ht).1 (beq_t e)
    obtain ⟨a1, h0⟩ := KC.Benes.andB_true h0
    obtain ⟨a2, a3⟩ := KC.Benes.andB_true h0
    exact ⟨Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true a3⟩
  · have h1 := (KC.Co2R3.Snd.bif_true ht).2 (nbeqF e)
    rw [PackFld.strictB_eqP, PackFld.strictB_eqP] at h1
    obtain ⟨a1, h1⟩ := KC.Benes.andB_true h1
    obtain ⟨a2, a3⟩ := KC.Benes.andB_true h1
    exact ⟨lt_of_blt a1, lt_of_blt a2, Nat.eq_of_beq_eq_true a3⟩
  · have h1 := (KC.Co2R3.Snd.bif_true ho).2 (nbeqF e)
    have h2 := (KC.Co2R3.Snd.bif_true h1).1 (blt_t he)
    rw [PackFld.strictB_eqP] at h2
    exact h2
  · have := (KC.Co2R3.Snd.bif_true (allN_spec hd i hi)).1 (beq_t e)
    exact Bool.false_ne_true this
  · have := (KC.Co2R3.Snd.bif_true hz).1 (beq_t e)
    exact Bool.false_ne_true this

theorem fClose_spec {G : Nat → Nat → Nat} {FL j r l : Nat} (h : fClose G FL j r l = true)
    (hA : fG G l (tA r) < 2 ^ 18) (hB : fG G l (tB r) < 2 ^ 18) (hC : fG G l (tC r) < 2 ^ 18) :
    fPos r l < 60 ∧ fStepK G l (tA r, tB r, tC r) = TF FL (fPos r l) ∧
      (fPos r l = 0 ∨ fPar (fRec FL (fPos r l)) < j ∨
        (fPar (fRec FL (fPos r l)) = j ∧ fLab (fRec FL (fPos r l)) ≤ l)) := by
  unfold fClose at h
  rw [PackFld.strictB_eqP, PackFld.strictB_eqP] at h
  obtain ⟨h1, h⟩ := KC.Benes.andB_true h
  obtain ⟨h2, h3⟩ := KC.Benes.andB_true h
  obtain ⟨e1, e2, e3⟩ := mapK_eq hA hB hC (Nat.eq_of_beq_eq_true h2)
  refine ⟨lt_of_blt h1, ?_, ?_⟩
  · unfold fStepK map3 TF
    rw [e1, e2, e3]
  · by_cases e0 : fPos r l = 0
    · exact Or.inl e0
    · have := (KC.Co2R3.Snd.bif_true h3).2 (nbeqF e0)
      by_cases e4 : fPar (fRec FL (fPos r l)) < j
      · exact Or.inr (Or.inl e4)
      · obtain ⟨a, b⟩ := KC.Benes.andB_true ((KC.Co2R3.Snd.bif_true this).2 (blt_false e4))
        exact Or.inr (Or.inr ⟨Nat.eq_of_beq_eq_true a, KC.Co2R3.Snd.ble_t b⟩)

theorem f_replay {G : Nat → Nat → Nat} {FL FK : Nat} (h : fAll G FL FK = true)
    (hG : ∀ j < 60, ∀ l < 2, fG G l (tA (fRec FL j)) < 2 ^ 18 ∧ fG G l (tB (fRec FL j)) < 2 ^ 18 ∧
      fG G l (tC (fRec FL j)) < 2 ^ 18) :
    R3 (fStepK G) 2 base3 60 (TF FL) (fun j => fPar (fRec FL j)) (fun j => fLab (fRec FL j))
      (fun j l => fPos (fRec FL j) l) := by
  have hF : ∀ j < 60, FAt G FL FK j := fun j hj => fAt_of (allN_spec h j hj)
  have h0 := (hF 0 (by decide)).root rfl
  have hcl : ∀ j < 60, ∀ l < 2, _ := fun j hj l hl =>
    fClose_spec ((hF j hj).close l hl) (hG j hj l hl).1 (hG j hj l hl).2.1 (hG j hj l hl).2.2
  refine ⟨by decide, BK_triple h0.1, h0.2.1, h0.2.2, fun a ha b hb e => ?_, fun i hi0 hi => ?_,
    fun i hi0 hi => ?_, fun j hj l hl => ?_⟩
  · have ek : tK (fRec FL a) = tK (fRec FL b) := by
      unfold TF at e
      simp only [Prod.mk.injEq] at e
      rw [tK_split, tK_split, e.1, e.2.1, e.2.2]
    rcases Nat.lt_trichotomy a b with h1 | h1 | h1
    · exact absurd ek ((hF b hb).dist a h1)
    · exact h1
    · exact absurd ek.symm ((hF a ha).dist b h1)
  · obtain ⟨t1, t2, t3⟩ := (hF i hi).tree (by omega)
    refine ⟨t1, t2, ?_⟩
    have := (hcl (fPar (fRec FL i)) (by omega) _ t2).2.1
    rw [t3] at this
    exact this.symm
  · have := (hF i (by omega)).order (by omega) hi
    unfold lexB at this
    unfold LexLt
    by_cases e : fPar (fRec FL i) < fPar (fRec FL (i + 1))
    · exact Or.inl e
    · obtain ⟨a, b⟩ := KC.Benes.andB_true ((KC.Co2R3.Snd.bif_true this).2 (blt_false e))
      exact Or.inr ⟨Nat.eq_of_beq_eq_true a, lt_of_blt b⟩
  · obtain ⟨p1, p2, p3⟩ := hcl j hj l hl
    refine ⟨p1, p2, ?_⟩
    rcases p3 with e | e | ⟨e1, e2⟩
    · exact Or.inl e
    · right
      unfold LexLt
      omega
    · right
      unfold LexLt
      omega

theorem f_facts {G : Nat → Nat → Nat} {FL FK : Nat} (h : fAll G FL FK = true) {j : Nat} (hj : j < 60) :
    FAt G FL FK j := fAt_of (allN_spec h j hj)

end CFSG.KS.ONK3

end
