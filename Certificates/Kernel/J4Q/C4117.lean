module

public import CFSG.Sporadic.J4.QT2LocMain
public import CFSG.Sporadic.J4.QT2LocCntProof
public import CFSG.Sporadic.J4.QTRankProof
public import CFSG.Sporadic.J4.QTCheck
public import Certificates.Kernel.J4Q.Orbits
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Sporadic.J4.QTOutChar

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelJ4Q

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2

theorem tMasks_chk : andB (Nat.beq (lenK (fstsK (ptsK OR.s0))) 276)
    (andB (distinctK (fstsK (ptsK OR.s0))) (allLtK 2048 (fstsK (ptsK OR.s0)))) = true := by
  quickRfl

open Certificates in
open CFSG in
open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 in
theorem c4117 : (tMasks.length = 276 ∧ tMasks.Nodup ∧ ∀ c ∈ tMasks, c < 2048)
    ∧ ((orbits.getD 0 (1, [], [])).1 = 1) := by
  obtain ⟨h1, h23⟩ := andB_true tMasks_chk
  obtain ⟨h2, h3⟩ := andB_true h23
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · rw [tMasks_eq, ← lenK_eq]
    exact Nat.eq_of_beq_eq_true h1
  · rw [tMasks_eq]
    exact nodup_of_distinctK h2
  · rw [tMasks_eq]
    exact allLtK_spec h3

end CertificateChecks.KernelJ4Q

end

namespace CFSG.EvenSporadicStandard.J4Std.DataLocal
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.QT
open CFSG.Sporadic.J4.QT2

public theorem exists_conj_eta_one
    (hM : MatFacts) {c : ℕ} (hc : c ∈ tMasks) :
    ∃ g ∈ Hj, g * eta uJ 11 1 * g⁻¹ = eta uJ 11 c := by
  have hroot : (orbits.getD 0 (1, [], [])).1 = 1 := CertificateChecks.KernelJ4Q.c4117.2
  have hoo : orbits.getD 0 (1, [], []) ∈ orbits := by
    by_contra hnot
    have hdef : orbits.getD 0 (1, [], []) = (1, [], []) := by
      rw [List.getD_eq_getElem?_getD]
      cases h : orbits[0]? with
      | none => rfl
      | some y =>
        exact absurd (List.mem_of_getElem? h) (by simpa [List.getD_eq_getElem?_getD, h] using hnot)
    have hz : tMasks = [] := by
      simp only [tMasks, hdef]
      rfl
    rw [hz] at hc
    simp at hc
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (orbits.getD 0 (1, [], [])).2.1, p.1 = c := by
    simpa [tMasks] using hc
  obtain ⟨hlet, hfold⟩ := orbit_words _ hoo p hp
  rw [hroot] at hfold
  refine ⟨(p.2.map XJ).prod, ?_, ?_⟩
  · refine Subgroup.list_prod_mem Hj ?_
    intro x hx
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hx
    exact XJ_mem (hlet ℓ hℓ)
  · rw [word_conj XJ act p.2 (fun ℓ hℓ => hX_all hM (hlet ℓ hℓ)), hfold]

end CFSG.EvenSporadicStandard.J4Std.DataLocal
