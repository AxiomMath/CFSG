module

public import CFSG.LocalAnalysis.StandardType.GGDepED4Defs
public import CFSG.LocalAnalysis.StandardType.GGDepECheck
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.StandardType

open CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


open Certificates.DepASmall

@[expose] def ggDepED4Cases (p c0 : Nat) (wits : List GGDepANWit) : Bool :=
  let m := (p - 1) % p
  let n := (p - 1) % p
  let HS := (ggDepEAllVecs p 7).filter fun ha =>
    (List.range 6).all fun c => c == 0 || c == 5 || ha.getD c 0 == (if c == c0 then n else 0)
  let AS := (ggDepEAllVecs p 7).filter fun aa =>
    (List.range 6).all fun c =>
      c == 0 || c == 5 || ggDepANDot p aa (ggDepEH p c) == (if c == c0 then m else 0)
  HS.all fun ha => AS.all fun aa =>
    if ggDepANDot p aa ha == 2 % p && aa.getD 6 0 % p != 0 then
      wits.any (fun w => ggDepEWitTest p w ha aa)
    else true

@[expose] def ggDepED4Check (data : List (Nat × List GGDepANWit)) : Bool :=
  data.all (fun e => e.2.all (ggDepANWitValid 7)) && [1, 2, 4].all fun c0 =>
    match data.lookup c0 with
    | none => false
    | some wits => ggDepED4Cases 3 c0 wits

@[expose] def ggDepED4Data : List (Nat × List GGDepANWit) := [
  (1, [⟨6, [], 6, [5]⟩, ⟨1, [3], 1, [6, 2, 0, 6, 2, 3]⟩,
    ⟨0, [], 0, [6]⟩, ⟨0, [2], 0, [6, 5, 6, 4, 5, 6]⟩, ⟨0, [4, 1, 3, 2], 1, [6, 5, 3, 4, 2, 3]⟩,
    ⟨0, [], 2, [6, 5, 4, 3]⟩, ⟨0, [1, 6], 1, [3, 4, 5, 6, 2, 3]⟩]),
  (2, [⟨0, [], 0, [2, 6, 5, 6, 2]⟩, ⟨6, [], 6, [0]⟩,
    ⟨2, [3], 2, [6, 4, 5, 6, 4, 3]⟩, ⟨6, [], 6, [5]⟩, ⟨2, [], 2, [6, 0, 6]⟩,
    ⟨0, [], 1, [2, 6, 3, 4, 2, 3]⟩, ⟨0, [5, 3, 4, 1, 3, 2], 1, [6, 4, 5, 2, 6, 3, 4, 2, 3]⟩]),
  (4, [⟨6, [], 6, [5]⟩, ⟨5, [], 4, [4, 6, 0, 6, 5]⟩,
    ⟨2, [5, 4, 3], 0, [0, 6, 5, 4, 3, 2]⟩, ⟨1, [], 2, [3, 4, 6, 5, 4, 3]⟩,
    ⟨4, [], 5, [6, 0, 6, 2, 0, 6]⟩, ⟨0, [2, 3, 4, 1, 3, 2], 1, [5, 6, 4, 0, 6, 3, 4, 2, 3]⟩])]

private lemma l05nD4C_dot_alpha (p : Nat) (i : Fin 6) (v : GGDepAE p 7) :
    ggDepAdot (ggDepEα p i) v = v ⟨i.val, by omega⟩ := by
  rw [ggDepAdot]
  rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · simp [ggDepEα]
  · intro j _ hj
    simp only [ggDepEα]
    rw [ite_eq_right]
    · simp
    · intro hh; exact hj (Fin.ext hh)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l05nD4C_dot_ex (p : Nat) (v : GGDepAE p 7) :
    ggDepAdot v (ggDepEx p) = v ⟨6, by omega⟩ := by
  rw [ggDepAdot]
  rw [Finset.sum_eq_single ⟨6, by omega⟩]
  · simp [ggDepEx]
  · intro j _ hj
    simp only [ggDepEx]
    rw [ite_eq_right]
    · simp
    · intro hh; exact hj (Fin.ext hh)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l05nD4C_H_mem {ha : GGDepAE 3 7} (lh : List Nat) (hlh_len : lh.length = 7)
    (hlh_lt : ∀ a ∈ lh, a < 3) (hlh_toZ : ggDepANToZ 3 7 lh = ha) (c0 : Fin 6)
    (hpairs : ∀ c : Fin 6, c ≠ 0 → c ≠ 5 →
      ggDepAdot (ggDepEα 3 c) ha = (if c = c0 then (-1 : ZMod 3) else 0)) :
    lh ∈ (ggDepEAllVecs 3 7).filter (fun ha =>
      (List.range 6).all fun c =>
        c == 0 || c == 5 || ha.getD c 0 == (if c == c0.val then (3 - 1) % 3 else 0)) := by
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [← hlh_len]; exact lr7ec_mem_allVecs lh hlh_lt
  · rw [List.all_eq_true]
    intro c hc
    rw [List.mem_range] at hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · by_cases hc5 : c = 5
      · simp [hc5]
      · have hcfin0 : (⟨c, hc⟩ : Fin 6) ≠ 0 := by
          intro hh; exact hc0 (by simpa using congrArg Fin.val hh)
        have hcfin5 : (⟨c, hc⟩ : Fin 6) ≠ 5 := by
          intro hh; exact hc5 (by simpa using congrArg Fin.val hh)
        have hp := hpairs ⟨c, hc⟩ hcfin0 hcfin5
        have hdotc : ggDepAdot (ggDepEα 3 ⟨c, hc⟩) ha = (lh.getD c 0 : ZMod 3) := by
          rw [l05nD4C_dot_alpha, ← hlh_toZ]
          rfl
        rw [hdotc] at hp
        have hlt : lh.getD c 0 < 3 := by
          rw [List.getD_eq_getElem lh 0 (by rw [hlh_len]; omega)]
          exact hlh_lt _ (List.getElem_mem _)
        have hcoord : lh.getD c 0 = (if c == c0.val then 2 else 0) := by
          refine rc_cast_inj hlt (by split <;> omega) ?_
          rw [hp]
          by_cases hcc : c = c0.val
          · have hfin : (⟨c, hc⟩ : Fin 6) = c0 := Fin.ext hcc
            rw [ite_eq_left hfin, ite_eq_left (beq_iff_eq.mpr hcc)]
            decide
          · have hfin : (⟨c, hc⟩ : Fin 6) ≠ c0 := by
              intro hh; exact hcc (congrArg Fin.val hh)
            rw [ite_eq_right hfin, ite_eq_right (by simp [beq_iff_eq, hcc])]
            rfl
        rw [show (c == 0) = false by simp [hc0],
          show (c == 5) = false by simp [hc5], hcoord]
        simp [show (3 - 1) % 3 = 2 by norm_num]

private lemma l05nD4C_A_mem {aa : GGDepAE 3 7} (la : List Nat) (hla_len : la.length = 7)
    (hla_lt : ∀ a ∈ la, a < 3) (hla_toZ : ggDepANToZ 3 7 la = aa) (c0 : Fin 6)
    (hpairs : ∀ c : Fin 6, c ≠ 0 → c ≠ 5 →
      ggDepAdot aa (ggDepEh 3 c) = (if c = c0 then (-1 : ZMod 3) else 0)) :
    la ∈ (ggDepEAllVecs 3 7).filter (fun aa =>
      (List.range 6).all fun c =>
        c == 0 || c == 5 ||
          ggDepANDot 3 aa (ggDepEH 3 c) == (if c == c0.val then (3 - 1) % 3 else 0)) := by
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [← hla_len]; exact lr7ec_mem_allVecs la hla_lt
  · rw [List.all_eq_true]
    intro c hc
    rw [List.mem_range] at hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · by_cases hc5 : c = 5
      · simp [hc5]
      · have hcfin0 : (⟨c, hc⟩ : Fin 6) ≠ 0 := by
          intro hh; exact hc0 (by simpa using congrArg Fin.val hh)
        have hcfin5 : (⟨c, hc⟩ : Fin 6) ≠ 5 := by
          intro hh; exact hc5 (by simpa using congrArg Fin.val hh)
        have hp := hpairs ⟨c, hc⟩ hcfin0 hcfin5
        have hdotc : (ggDepANDot 3 la (ggDepEH 3 c) : ZMod 3) =
            ggDepAdot aa (ggDepEh 3 ⟨c, hc⟩) := by
          rw [ggDepANDot_cast (p := 3) (N := 7) la (ggDepEH 3 c) hla_len
            (by simp [ggDepEH])]
          rw [hla_toZ, lr7ec_toZ_EH c hc]
        have hcoord : ggDepANDot 3 la (ggDepEH 3 c) =
            (if c == c0.val then 2 else 0) := by
          refine rc_cast_inj (by rw [ggDepANDot]; exact Nat.mod_lt _ (by omega))
            (by split <;> omega) ?_
          rw [hdotc, hp]
          by_cases hcc : c = c0.val
          · have hfin : (⟨c, hc⟩ : Fin 6) = c0 := Fin.ext hcc
            rw [ite_eq_left hfin, ite_eq_left (beq_iff_eq.mpr hcc)]
            decide
          · have hfin : (⟨c, hc⟩ : Fin 6) ≠ c0 := by
              intro hh; exact hcc (congrArg Fin.val hh)
            rw [ite_eq_right hfin, ite_eq_right (by simp [beq_iff_eq, hcc])]
            rfl
        rw [show (c == 0) = false by simp [hc0],
          show (c == 5) = false by simp [hc5], hcoord]
        simp [show (3 - 1) % 3 = 2 by norm_num]

private lemma l05nD4C_cases_apply (p c0 : Nat) (wits : List GGDepANWit) (ha aa : List Nat)
    (hha : ha ∈ (ggDepEAllVecs p 7).filter (fun ha =>
      (List.range 6).all fun c =>
        c == 0 || c == 5 || ha.getD c 0 == (if c == c0 then (p - 1) % p else 0)))
    (haa : aa ∈ (ggDepEAllVecs p 7).filter (fun aa =>
      (List.range 6).all fun c =>
        c == 0 || c == 5 ||
          ggDepANDot p aa (ggDepEH p c) == (if c == c0 then (p - 1) % p else 0)))
    (h : ggDepED4Cases p c0 wits = true)
    (hcond : (ggDepANDot p aa ha == 2 % p && aa.getD 6 0 % p != 0) = true) :
    wits.any (fun w => ggDepEWitTest p w ha aa) = true := by
  simp only [ggDepED4Cases] at h
  have h1 := List.all_eq_true.mp h ha hha
  have h2 := List.all_eq_true.mp h1 aa haa
  rwa [ite_eq_left hcond] at h2

private theorem l05nD4C_check : ggDepED4Check ggDepED4Data = true := by decide +kernel

private theorem l05nD4C_sound (data : List (Nat × List GGDepANWit))
    (h : ggDepED4Check data = true) : GGDepED4Cells1 := by
  intro c0 hleaf ha αa hpairs hdot2 hx
  rw [ggDepED4Check, Bool.and_eq_true] at h
  obtain ⟨hvalid, hcheck⟩ := h
  have hc0_mem : c0.val ∈ [1, 2, 4] := by
    rcases hleaf with h1 | h2 | h4
    · rw [h1]; simp
    · rw [h2]; simp
    · rw [h4]; simp
  have h1 := List.all_eq_true.mp hcheck c0.val hc0_mem
  cases hlook : data.lookup c0.val with
  | none => rw [hlook] at h1; simp at h1
  | some wits =>
    rw [hlook] at h1
    obtain ⟨l₁, l₂, hdata, -⟩ := List.lookup_eq_some_iff.mp hlook
    subst hdata
    have hentry : ((c0.val, wits) : Nat × List GGDepANWit) ∈
        l₁ ++ ((c0.val, wits) : Nat × List GGDepANWit) :: l₂ := by simp
    obtain ⟨lh, -, hlh_len, hlh_lt, hlh_toZ⟩ := lr7ec_allVecs_three 7 ha
    obtain ⟨la, -, hla_len, hla_lt, hla_toZ⟩ := lr7ec_allVecs_three 7 αa
    have hpairsH : ∀ c : Fin 6, c ≠ 0 → c ≠ 5 →
        ggDepAdot (ggDepEα 3 c) ha = (if c = c0 then (-1 : ZMod 3) else 0) :=
      fun c h0 h5 => (hpairs c ⟨h0, h5⟩).2
    have hpairsA : ∀ c : Fin 6, c ≠ 0 → c ≠ 5 →
        ggDepAdot αa (ggDepEh 3 c) = (if c = c0 then (-1 : ZMod 3) else 0) :=
      fun c h0 h5 => (hpairs c ⟨h0, h5⟩).1
    have hHa_filter := l05nD4C_H_mem lh hlh_len hlh_lt hlh_toZ c0 hpairsH
    have hAa_filter := l05nD4C_A_mem la hla_len hla_lt hla_toZ c0 hpairsA
    have hdotN : ggDepANDot 3 la lh = 2 % 3 := by
      have hcast := ggDepANDot_cast (p := 3) (N := 7) la lh hla_len hlh_len
      rw [hla_toZ, hlh_toZ] at hcast
      rw [hdot2] at hcast
      have h2 : ((ggDepANDot 3 la lh : Nat) : ZMod 3) = ((2 % 3 : Nat) : ZMod 3) := by
        rw [ZMod.natCast_mod]; exact hcast
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      simpa [ggDepANDot, Nat.mod_mod] using h2
    have hxval : ggDepAdot αa (ggDepEx 3) = (la.getD 6 0 : ZMod 3) := by
      rw [← hla_toZ, l05nD4C_dot_ex]
      rfl
    have hv0 : la.getD 6 0 % 3 ≠ 0 := by
      intro hz
      have hzero : (la.getD 6 0 : ZMod 3) = 0 := by
        rw [← ZMod.natCast_mod (la.getD 6 0) 3, hz]; simp
      exact hx (by rw [hxval, hzero])
    have hcond : (ggDepANDot 3 la lh == 2 % 3 && la.getD 6 0 % 3 != 0) = true := by
      rw [Bool.and_eq_true]
      exact ⟨beq_iff_eq.mpr hdotN, bne_iff_ne.mpr hv0⟩
    obtain ⟨w, hwmem, hwtest⟩ := List.any_eq_true.mp
      (l05nD4C_cases_apply 3 c0.val wits lh la hHa_filter hAa_filter h1 hcond)
    have hwvalid : ggDepANWitValid 7 w = true :=
      List.all_eq_true.mp
        (List.all_eq_true.mp hvalid ((c0.val, wits) : Nat × List GGDepANWit) hentry) w hwmem
    obtain ⟨g, hgmem, hgtv⟩ := lr7ec_witTest_sound w hwvalid lh la hlh_len hla_len hdotN hwtest
    refine ⟨g, ?_, hgtv⟩
    rw [hlh_toZ, hla_toZ] at hgmem
    exact hgmem

theorem ggDepED4_cells1 : GGDepED4Cells1 := l05nD4C_sound ggDepED4Data l05nD4C_check

end CFSG.StandardType

end
