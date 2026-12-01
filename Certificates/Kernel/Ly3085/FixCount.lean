
module

public import Certificates.Kernel.Ly3085.FixCountBase

public import Certificates.Kernel.Ly3085.FixO1
public import Certificates.Kernel.Ly3085.Discharge

public section

noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.Ly.Omega CFSG.KS.LyOm CFSG.KC.LyOm CFSG.KC.LL CFSG.KC.Loop
open CertificateChecks.KernelSporSch
open Matrix MulAction

theorem card_fix_omega
    (hseed : LySeed)
    {x : J hseed} (hx : x ∈ lyH hseed) :
    Nat.card {y : orbit (J hseed) opE // x • y = y} =
      ∑ i : Fin 5, Nat.card {y : orbit (lyH hseed) (repOp hseed i.val) // (⟨x, hx⟩ : lyH hseed) • y = y} := by
  classical
  obtain ⟨-, hcov, hd, -⟩ := F1_all hseed
  rw [card_fix_finset x opE _ hcov, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [card_fix_finset (⟨x, hx⟩ : lyH hseed) (repOp hseed i.val) (subO hseed i) (by
      unfold subO
      rw [Set.Finite.coe_toFinset])]
    rfl
  · intro i _ j _ hij
    exact Finset.disjoint_filter_filter (hd hij)

theorem card_stab_le
    (hseed : LySeed)
    {X : Type*} [MulAction (lyH hseed) X] (q : X) {b n : ℕ} (hb : b ≤ Nat.card (orbit (lyH hseed) q))
    (hbn : b * n = 5859000000) : Nat.card (stabilizer (lyH hseed) q) ≤ n := by
  have h1 := orbit_stab hseed q
  rw [(F1 hseed).2.1] at h1
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hbn
      omega
    · exact h
  have : b * Nat.card (stabilizer (lyH hseed) q) ≤ b * n := by
    rw [hbn, ← h1]
    exact Nat.mul_le_mul_right _ hb
  exact Nat.le_of_mul_le_mul_left this hb0

theorem card_stab_eq
    (hseed : LySeed)
    (p : LyOperator) {o n : ℕ} (ho : Nat.card (orbit (lyH hseed) p) = o) (hon : o * n = 5859000000)
    (hn : 0 < o) : Nat.card (stabilizer (lyH hseed) p) = n := by
  have h1 := orbit_stab hseed p
  rw [(F1 hseed).2.1, ho, ← hon] at h1
  exact Nat.eq_of_mul_eq_mul_left hn h1

theorem stab_counts
    (hseed : LySeed) :
    (Nat.card (stabilizer (lyH hseed) (gRep hseed 2 • opE)) = 6048 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 2 • opE)) ∧ cls 0 (restr7 hseed (h : J hseed))} = 63 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 2 • opE)) ∧ cls 1 (restr7 hseed (h : J hseed))} = 672 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 2 • opE)) ∧ cls 2 (restr7 hseed (h : J hseed))} = 0 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 2 • opE)) ∧ cls 3 (restr7 hseed (h : J hseed))} = 0) ∧
    (Nat.card (stabilizer (lyH hseed) (gRep hseed 3 • opE)) = 2880 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 3 • opE)) ∧ cls 0 (restr7 hseed (h : J hseed))} = 211 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 3 • opE)) ∧ cls 1 (restr7 hseed (h : J hseed))} = 168 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 3 • opE)) ∧ cls 2 (restr7 hseed (h : J hseed))} = 0 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 3 • opE)) ∧ cls 3 (restr7 hseed (h : J hseed))} = 0) ∧
    (Nat.card (stabilizer (lyH hseed) (gRep hseed 4 • opE)) = 1008 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 4 • opE)) ∧ cls 0 (restr7 hseed (h : J hseed))} = 105 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 4 • opE)) ∧ cls 1 (restr7 hseed (h : J hseed))} = 168 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 4 • opE)) ∧ cls 2 (restr7 hseed (h : J hseed))} = 0 ∧
      Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 4 • opE)) ∧ cls 3 (restr7 hseed (h : J hseed))} =
        0) := by
  obtain ⟨-, -, -, -, -, o2, o3, o4⟩ := F1_all hseed
  have p2 : 968750 ≤ Nat.card (orbit (lyH hseed) (pairOp (gRep hseed 2 • opE))) :=
    (card_orbit_o2_sp hseed).trans (card_orbit_le_of_map (G := lyH hseed) Prod.snd
      (fun h x => Prod.smul_snd h x) (pairOp (gRep hseed 2 • opE)))
  obtain ⟨g20, g21⟩ := k2_gens hseed
  obtain ⟨g30, g31, g32⟩ := k3_gens hseed
  obtain ⟨g40, g41, g42, g43⟩ := k4_gens hseed
  exact ⟨⟨card_stab_eq hseed _ o2 (by norm_num) (by norm_num),
      h2_counts hseed _ g20 g21 (card_stab_le hseed _ p2 (by norm_num))⟩,
    ⟨card_stab_eq hseed _ o3 (by norm_num) (by norm_num),
      h3_counts hseed _ g30 g31 g32 (card_stab_le hseed _ (card_orbit_o3_pair hseed) (by norm_num))⟩,
    ⟨card_stab_eq hseed _ o4 (by norm_num) (by norm_num),
      h4_counts hseed _ g40 g41 g42 g43 (card_stab_le hseed _ (card_orbit_o4_pair hseed) (by norm_num))⟩⟩

theorem fix_le
    (hseed : LySeed)
    {x : J hseed} (hx : x ∈ lyH hseed) (k : ℕ) (hk : cls k (restr7 hseed x)) {kc b1 b2 b3 b4 : ℕ}
    (hC : Nat.card (Subgroup.centralizer ({(⟨x, hx⟩ : lyH hseed)} : Set (lyH hseed))) ≤ kc)
    (h1 : Nat.card {y : orbit (lyH hseed) (gRep hseed 1 • opE) // (⟨x, hx⟩ : lyH hseed) • y = y} ≤ b1)
    (h2 : kc * Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 2 • opE)) ∧
      cls k (restr7 hseed (h : J hseed))} ≤ b2 * 6048)
    (h3 : kc * Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 3 • opE)) ∧
      cls k (restr7 hseed (h : J hseed))} ≤ b3 * 2880)
    (h4 : kc * Nat.card {h : lyH hseed // h ∈ stabilizer (lyH hseed) (pairOp (gRep hseed 4 • opE)) ∧
      cls k (restr7 hseed (h : J hseed))} ≤ b4 * 1008) :
    Nat.card {y : orbit (J hseed) opE // x • y = y} ≤ 1 + b1 + b2 + b3 + b4 := by
  obtain ⟨⟨s2, -⟩, ⟨s3, -⟩, ⟨s4, -⟩⟩ := stab_counts hseed
  obtain ⟨-, -, -, o0, -⟩ := F1_all hseed
  rw [card_fix_omega hseed hx, Fin.sum_univ_five]
  have e1 : repOp hseed (1 : Fin 5).val = gRep hseed 1 • opE := repOp_pos hseed (by decide)
  have e2 : repOp hseed (2 : Fin 5).val = gRep hseed 2 • opE := repOp_pos hseed (by decide)
  have e3 : repOp hseed (3 : Fin 5).val = gRep hseed 3 • opE := repOp_pos hseed (by decide)
  have e4 : repOp hseed (4 : Fin 5).val = gRep hseed 4 • opE := repOp_pos hseed (by decide)
  have e0 : repOp hseed (0 : Fin 5).val = opE := repOp_zero hseed
  rw [e0, e1, e2, e3, e4]
  have f0 : Nat.card {y : orbit (lyH hseed) opE // (⟨x, hx⟩ : lyH hseed) • y = y} ≤ 1 := by
    have : Finite (orbit (lyH hseed) opE) := Nat.finite_of_card_ne_zero (by rw [o0]; norm_num)
    have := Nat.card_le_card_of_injective (Subtype.val : {y : orbit (lyH hseed) opE //
      (⟨x, hx⟩ : lyH hseed) • y = y} → orbit (lyH hseed) opE) Subtype.val_injective
    omega
  have c2 := conj_count_le hseed (p := gRep hseed 2 • opE) (stab_le_pair hseed _) k (t := ⟨x, hx⟩) hk
  have c3 := conj_count_le hseed (p := gRep hseed 3 • opE) (stab_le_pair hseed _) k (t := ⟨x, hx⟩) hk
  have c4 := conj_count_le hseed (p := gRep hseed 4 • opE) (stab_le_pair hseed _) k (t := ⟨x, hx⟩) hk
  have f2 := fix_bound hseed s2 (by norm_num) c2 hC h2
  have f3 := fix_bound hseed s3 (by norm_num) c3 hC h3
  have f4 := fix_bound hseed s4 (by norm_num) c4 hC h4
  omega

theorem fix_counts
    (hseed : LySeed) :
    Nat.card {y : orbit (J hseed) opE // lyt hseed • y = y} ≤ 2772 ∧
      Nat.card {y : orbit (J hseed) opE // lyYB hseed • y = y} ≤ 243 ∧
      Nat.card {y : orbit (J hseed) opE // lyTA hseed • y = y} ≤ 156 ∧
      Nat.card {y : orbit (J hseed) opE // lyTB hseed • y = y} ≤ 6 := by
  obtain ⟨k0, k1, k2, k3⟩ := class_facts hseed
  obtain ⟨⟨-, a0, a1, a2, a3⟩, ⟨-, b0, b1, b2, b3⟩, ⟨-, c0, c1, c2, c3⟩⟩ := stab_counts hseed
  obtain ⟨-, -, -, -, o1, -⟩ := F1_all hseed
  obtain ⟨⟨pT, eT⟩, ⟨pY, eY⟩, ⟨pA, eA⟩, ⟨pB, eB⟩⟩ := px_facts hseed
  have hY : lyYB hseed ∈ lyH hseed := wordJ_mem hseed _
  have hA : lyTA hseed ∈ lyH hseed := wordJ_mem hseed _
  have hB : lyTB hseed ∈ lyH hseed := wordJ_mem hseed _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := o1_fix_le hseed o1 (lyt_mem_lyH hseed) pT eT CFSG.KD.LyOm.o1xt
    rw [o1_sum CFSG.KD.LyO1.FixTT.all CFSG.KD.LyO1.sumTT] at h1
    have := fix_le hseed (lyt_mem_lyH hseed) 0 k0 (card_centralizer_t hseed) h1 (b2 := 150) (b3 := 1055) (b4 := 1500)
      (by rw [a0]) (by rw [b0]) (by rw [c0])
    omega
  · have h1 := o1_fix_le hseed o1 hY pY eY CFSG.KD.LyOm.o1xy
    rw [o1_sum CFSG.KD.LyO1.FixYB.all CFSG.KD.LyO1.sumYB] at h1
    have := fix_le hseed hY 1 k1 (card_centralizer_yB hseed) h1 (b2 := 80) (b3 := 42) (b4 := 120)
      (by rw [a1]) (by rw [b1]) (by rw [c1])
    omega
  · have h1 := o1_fix_le hseed o1 hA pA eA CFSG.KD.LyOm.o1xa
    rw [o1_sum CFSG.KD.LyO1.FixTA.all CFSG.KD.LyO1.sumTA] at h1
    have := fix_le hseed hA 2 k2 le_rfl h1 (b2 := 0) (b3 := 0) (b4 := 0)
      (by rw [a2]; norm_num) (by rw [b2]; norm_num) (by rw [c2]; norm_num)
    omega
  · have h1 := o1_fix_le hseed o1 hB pB eB CFSG.KD.LyOm.o1xb
    rw [o1_sum CFSG.KD.LyO1.FixTB.all CFSG.KD.LyO1.sumTB] at h1
    have := fix_le hseed hB 3 k3 le_rfl h1 (b2 := 0) (b3 := 0) (b4 := 0)
      (by rw [a3]; norm_num) (by rw [b3]; norm_num) (by rw [c3]; norm_num)
    omega

end CertificateChecks.KernelLy.Omega

end

end
