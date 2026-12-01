
module

public import Certificates.Kernel.Ly3085.Facts3085Base

public import Certificates.Kernel.Ly3085.FixCount
public import CFSG.RankThree.PartOne.KS.LyFiveGeneric

public section

noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.Ly.Omega
open MulAction

section

variable (hseed : LySeed)
include hseed

theorem stabilizer_omE : stabilizer (J hseed) (omE hseed) = lyH hseed := by
  rw [← (F1 hseed).1]
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact Subtype.ext_iff

theorem exists_subO (y : orbit (J hseed) opE) : ∃ i, y.1 ∈ subO hseed i := by
  classical
  have h := (F1_all hseed).2.1
  have hy : y.1 ∈ ((Finset.univ.biUnion (subO hseed) : Finset LyOperator) : Set LyOperator) := by
    rw [h]; exact y.2
  simpa using hy

@[expose] def lab (y : orbit (J hseed) opE) : Fin 5 := Classical.choose (exists_subO hseed y)

theorem subO_unique {y : LyOperator} {i j : Fin 5} (hi : y ∈ subO hseed i) (hj : y ∈ subO hseed j) :
    i = j := by
  by_contra hij
  exact Finset.disjoint_left.1 ((F1_all hseed).2.2.1 hij) hi hj

theorem lab_spec (y : orbit (J hseed) opE) : y.1 ∈ subO hseed (lab hseed y) := Classical.choose_spec (exists_subO hseed y)

theorem lab_eq_iff (y : orbit (J hseed) opE) (i : Fin 5) : lab hseed y = i ↔ y.1 ∈ subO hseed i :=
  ⟨fun h => h ▸ lab_spec hseed y, fun h => subO_unique hseed (lab_spec hseed y) h⟩

theorem lab_omE : lab hseed (omE hseed) = 0 := by
  rw [lab_eq_iff hseed, mem_subO_iff hseed, Fin.val_zero, repOp_zero hseed]
  exact mem_orbit_self opE

theorem card_lab (i : Fin 5) [Fintype (orbit (J hseed) opE)] :
    (Finset.univ.filter (fun p : orbit (J hseed) opE => lab hseed p = i)).card = subSizes i := by
  classical
  have hsub : ∀ y ∈ subO hseed i, y ∈ orbit (J hseed) opE := by
    intro y hy
    have h := (F1_all hseed).2.1
    have : y ∈ ((Finset.univ.biUnion (subO hseed) : Finset LyOperator) : Set LyOperator) := by
      simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
        Set.mem_iUnion, Finset.mem_coe]
      exact ⟨i, hy⟩
    rw [h] at this
    exact this
  have e : (Finset.univ.filter (fun p : orbit (J hseed) opE => lab hseed p = i)).card = (subO hseed i).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ q _ e => Subtype.ext e)
      (fun y hy => ⟨⟨y, hsub y hy⟩, ?_, rfl⟩)
    · exact (lab_eq_iff hseed p i).1 (Finset.mem_filter.1 hp).2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (lab_eq_iff hseed _ i).2 hy⟩
  rw [e, card_subO hseed]
  obtain ⟨-, -, -, h0, h1, h2, h3, h4⟩ := F1_all hseed
  fin_cases i
  · change Nat.card (orbit (lyH hseed) (repOp hseed 0)) = 1
    rw [repOp_zero hseed]; exact h0
  · change Nat.card (orbit (lyH hseed) (repOp hseed 1)) = 19530
    rw [repOp_pos hseed (by decide)]; exact h1
  · change Nat.card (orbit (lyH hseed) (repOp hseed 2)) = 968750
    rw [repOp_pos hseed (by decide)]; exact h2
  · change Nat.card (orbit (lyH hseed) (repOp hseed 3)) = 2034375
    rw [repOp_pos hseed (by decide)]; exact h3
  · change Nat.card (orbit (lyH hseed) (repOp hseed 4)) = 5812500
    rw [repOp_pos hseed (by decide)]; exact h4

theorem isPreprimitive_omega : IsPreprimitive (J hseed) (orbit (J hseed) opE) := by
  classical
  have hfin : Finite (orbit (J hseed) opE) :=
    Nat.finite_of_card_ne_zero (by rw [(F1 hseed).2.2]; norm_num)
  let _ : Fintype (orbit (J hseed) opE) := Fintype.ofFinite _
  refine CFSG.Sporadic.Th.isPreprimitive_of_suborbit_labels (omE hseed) (lyH hseed) (fun h hh => ?_) (lab hseed)
    (fun h hh p => ?_) (fun p q hpq => ?_) (fun S hS hdvd => ?_)
  · rw [← stabilizer_omE hseed] at hh
    exact hh
  · rw [lab_eq_iff hseed]
    exact smul_mem_subO hseed hh (lab_spec hseed p)
  · have hp := (mem_subO_iff hseed _ _).1 (lab_spec hseed p)
    have hq := (mem_subO_iff hseed _ _).1 (hpq ▸ lab_spec hseed q)
    obtain ⟨⟨u, hu⟩, hup⟩ := hp
    obtain ⟨⟨v, hv⟩, hvq⟩ := hq
    refine ⟨v * u⁻¹, (lyH hseed).mul_mem hv ((lyH hseed).inv_mem hu), Subtype.ext ?_⟩
    change (v * u⁻¹) • p.1 = q.1
    rw [← hup, ← hvq]
    change (v * u⁻¹) • (u • repOp hseed (lab hseed p).val) = v • repOp hseed (lab hseed p).val
    rw [← mul_smul, inv_mul_cancel_right]
  · rw [lab_omE hseed] at hS ⊢
    have hsum : (∑ i ∈ S, (Finset.univ.filter (fun p : orbit (J hseed) opE => lab hseed p = i)).card) =
        ∑ i ∈ S, subSizes i := Finset.sum_congr rfl fun i _ => card_lab hseed i
    have hcard : Fintype.card (orbit (J hseed) opE) = 8835156 := by
      rw [Fintype.card_eq_nat_card, (F1 hseed).2.2]
    rw [hsum, hcard] at hdvd
    exact subSizes_blocks S hS hdvd

theorem orderOf_lyYB : orderOf (lyYB hseed) = 3 := by
  obtain ⟨-, k1, -, -⟩ := class_facts hseed
  have k : restr7 hseed (lyYB hseed) ^ 3 = 1 ∧ restr7 hseed (lyYB hseed) ≠ 1 := by
    unfold cls at k1
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at k1
    exact ⟨k1.1, k1.2.1⟩
  have hY : lyYB hseed ∈ lyH hseed := wordJ_mem hseed _
  have hS := lyH_le_stabU hseed hY
  have e3 : restr7 hseed (lyYB hseed * lyYB hseed * lyYB hseed) = restr7 hseed 1 := by
    rw [restr7_mul hseed ((stabU hseed).mul_mem hS hS) hS, restr7_mul hseed hS hS, restr7_one hseed, ← k.1]
    rw [pow_succ, pow_two]
  have hpow : lyYB hseed ^ 3 = 1 := by
    rw [pow_succ, pow_two]
    exact restr7_inj hseed (F1 hseed).2.1.le ((lyH hseed).mul_mem ((lyH hseed).mul_mem hY hY) hY) (lyH hseed).one_mem e3
  have hne : lyYB hseed ≠ 1 := fun e => k.2 (by rw [e, restr7_one hseed])
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime hpow hne

theorem lyFacts : LyFacts hseed := by
  refine ⟨card_J_S hseed, isSimpleGroup_J_S hseed, (F1 hseed).1, (F1 hseed).2.1, (F1 hseed).2.2, isPreprimitive_omega hseed, lyt_fix hseed,
    (fix_counts hseed).1, (fix_counts hseed).2.1, (fix_counts hseed).2.2.1, (fix_counts hseed).2.2.2, orderOf_lyYB hseed, ?_⟩
  have hY : lyYB hseed ∈ lyH hseed := wordJ_mem hseed _
  rw [CFSG.RankThree.PartOne.card_centralizer_inf_eq (lyH hseed) (lyYB hseed) hY]
  exact card_centralizer_yB hseed

end

end CertificateChecks.KernelLy.Omega

end
