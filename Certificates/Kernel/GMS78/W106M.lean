module

public import Certificates.Kernel.GMS78.NM
public import Certificates.Kernel.GMS78.W
public import Certificates.Data.GMS78RuAsmNA
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.Init

public section

namespace CertificateChecks.KernelGMS78

open CFSG.KC.GMS CFSG.ComponentClassification.GMS78.RuPi7 CFSG.ComponentClassification.GMS78.RuAsm
  CFSG.CosetTable

abbrev relsP2 : List (List Nat) :=
  (relsC ++ relsA ++ relsE).filter fun c => c.all fun x => x != 10 && x != 11

theorem relP2_ok : kRel relsP2 ADC TAU NIMG NIMGI = true := by
  quickRfl

theorem nRelP2 : ∀ c ∈ relsP2, CFSG.GMS78RuN.nEvalW (wordOfCodes 7 c) = CFSG.GMS78RuN.nOneT := by
  have h := (nm_sound _ _ _ _ _ _ _ _ _ _ _ _ _ bindNC_ok inv_ok gll_ok bindTW_ok bindImg_ok rT_ok
    zero_ok nmR_all id_ok faith_ok img_ok relP2_ok clo_ok a0_ok).2.2.2.2.2.1
  intro c hc
  have h' := List.all_eq_true.1 h c hc
  exact beq_iff_eq.1 h'

theorem code_lt {c : List Nat} (hc : c ∈ relsC ++ relsA ++ relsE) : ∀ x ∈ c, x < 14 := by
  intro x hx
  have key : ∀ {R : List (List (Nat × Bool))} {rs : List (List Nat)},
      CFSG.KC.Ord.relsBounded R 9 = true → CFSG.KC.GMSW.relsEqK R (CFSG.KC.GMSW.mkCodesK rs) = true →
        c ∈ rs → x < 14 := by
    intro R rs hb hR hc'
    have hmem : c.map CFSG.KC.GMSW.codeLetK ∈ R := by
      rw [CFSG.KC.GMSW.relsEqK_eq hR, CFSG.KC.GMSW.mkCodesK_eq]
      exact List.mem_map_of_mem hc'
    exact (CFSG.KC.GMSW.codeLetK_of_ne (W.ne_bad hb hmem (List.mem_map_of_mem hx))).1
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · exact key W.RC_bd W.RC_bind hc
    · exact key W.RA_bd W.RA_bind hc
  · exact key W.RE_bd W.RE_bind hc

theorem five_not_mem : (⟨5, by decide⟩ : Fin 7) ∉ ruSub2 := by decide

theorem ruNACheckModel_ok : ruNACheckModel = true := by
  unfold ruNACheckModel
  rw [List.all_eq_true]
  intro r hr
  cases hs : (renumber ruSub2 r).isNone
  · obtain ⟨w', hw'⟩ : ∃ w', renumber ruSub2 r = some w' := by
      cases h : renumber ruSub2 r with
      | none => rw [h] at hs; exact absurd hs (by decide)
      | some w' => exact ⟨w', rfl⟩
    have hlet := map_renumber ruSub2 r w' hw'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    have hall : (c.all fun x => x != 10 && x != 11) = true := by
      rw [List.all_eq_true]
      intro x hx
      have hx14 := code_lt hc x hx
      have hmem : ((⟨x / 2, by omega⟩ : Fin 7), x % 2 == 0) ∈ wordOfCodes 7 c :=
        List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨⟨x / 2, by omega⟩,
          List.mem_filter.2 ⟨List.mem_finRange _, by simp⟩, rfl⟩⟩
      rw [← hlet] at hmem
      obtain ⟨l, -, hl⟩ := List.mem_map.1 hmem
      have hS : (⟨x / 2, by omega⟩ : Fin 7) ∈ ruSub2 := by
        have e : ruSub2.get l.1 = ⟨x / 2, by omega⟩ := congrArg Prod.fst hl
        rw [← e]
        exact List.get_mem _ _
      by_contra hne
      have h5 : x / 2 = 5 := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and_or, not_not] at hne
        omega
      exact five_not_mem (by simpa [h5] using hS)
    have hP : c ∈ relsP2 := List.mem_filter.2 ⟨hc, hall⟩
    simp [nRelP2 c hP]
  · rfl

end CertificateChecks.KernelGMS78

end
