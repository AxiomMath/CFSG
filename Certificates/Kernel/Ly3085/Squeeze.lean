
module

public import Certificates.Kernel.Ly3085.SqueezeBase

public import Certificates.Kernel.Ly3085.O1Count
public import Certificates.Kernel.Ly3085.O2Count
public import Certificates.Kernel.Ly3085.O34Count
public import Certificates.Kernel.Ly3085.Facts

public noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.Ly.Omega CFSG.KS.LyOm CFSG.KC.LyOm CFSG.KC.LL
open CertificateChecks.KernelSporSch
open Matrix MulAction

open Classical in
theorem F1_all
    (hseed : LySeed) :
    (stabilizer (J hseed) opE = lyH hseed ∧ Nat.card (lyH hseed) = 5859000000 ∧ Nat.card (orbit (J hseed) opE) = 8835156) ∧
      ((Finset.univ.biUnion (subO hseed) : Finset LyOperator) : Set LyOperator) = orbit (J hseed) opE ∧
      (Pairwise fun i j => Disjoint (subO hseed i) (subO hseed j)) ∧
      Nat.card (orbit (lyH hseed) opE) = 1 ∧ Nat.card (orbit (lyH hseed) (gRep hseed 1 • opE)) = 19530 ∧
      Nat.card (orbit (lyH hseed) (gRep hseed 2 • opE)) = 968750 ∧
      Nat.card (orbit (lyH hseed) (gRep hseed 3 • opE)) = 2034375 ∧
      Nat.card (orbit (lyH hseed) (gRep hseed 4 • opE)) = 5812500 := by
  classical
  obtain ⟨z1, u2, n3, s3, u4, d24⟩ := beta_facts hseed
  have r1 := beta_rep1 hseed
  have r2 := beta_rep2 hseed
  have r3 := beta_rep3 hseed
  have r4 := beta_rep4 hseed
  have c1 := card_orbit_o1 hseed
  have c2 := card_orbit_o2 hseed
  have c3 := card_orbit_o3 hseed
  have c4 := card_orbit_o4 hseed
  have hne : ∀ c : J hseed, 2 ≤ Nat.card (orbit (lyH hseed) (c • opE)) → ∀ g : lyH hseed, g • opE ≠ c • opE := by
    intro c hc g e
    rw [orbit_opE hseed] at e
    have h1 : orbit (lyH hseed) (c • opE) = {opE} := by
      rw [← e]
      ext x
      constructor
      · rintro ⟨g', rfl⟩
        exact orbit_opE hseed g'
      · rintro rfl
        exact mem_orbit_self _
    rw [h1, Nat.card_unique] at hc
    omega
  have hd : Pairwise fun i j => Disjoint (subO hseed i) (subO hseed j) := by
    have key : ∀ i j : Fin 5, i < j → Disjoint (subO hseed i) (subO hseed j) := by
      intro i j hij
      unfold subO
      apply disjoint_orbits hseed
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals simp only [repOp_zero hseed]
      all_goals first
        | rw [repOp_pos hseed (by decide)]
      all_goals try first
        | rw [repOp_pos hseed (by decide)]
      · exact hne _ (by omega)
      · exact hne _ (by omega)
      · exact hne _ (by omega)
      · exact hne _ (by omega)
      · exact sep_of_beta hseed fun g e => by
          rw [r1, z1, form_zero hseed, r2] at e
          have := u2
          rw [← e] at this
          simp at this
      · exact sep_of_beta hseed fun g e => by
          rw [r1, z1, form_zero hseed, r3] at e
          exact n3 e.symm
      · exact sep_of_beta hseed fun g e => by
          rw [r1, z1, form_zero hseed, r4] at e
          have := u4
          rw [← e] at this
          simp at this
      · exact sep_of_beta hseed fun g e => by
          rw [r2, beta2_fixed hseed, r3] at e
          exact s3 (e ▸ u2)
      · exact sep_of_beta hseed fun g e => by
          rw [r2, beta2_fixed hseed, r4] at e
          exact d24 e
      · exact sep_of_beta hseed fun g e => by
          rw [r3, r4] at e
          exact s3 ((form_unit hseed g (fm CFSG.KD.LyOm.BE3)).1 (by rw [e]; exact u4))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hsum : 8835156 ≤ ∑ i, (subO hseed i).card := by
    rw [Fin.sum_univ_five, card_subO hseed, card_subO hseed, card_subO hseed, card_subO hseed, card_subO hseed]
    have : Nonempty (orbit (lyH hseed) (repOp hseed 0)) := ⟨⟨_, mem_orbit_self _⟩⟩
    have : Finite (orbit (lyH hseed) (repOp hseed 0)) := Set.finite_coe_iff.2 (Set.toFinite _)
    have h0 : 1 ≤ Nat.card (orbit (lyH hseed) (repOp hseed 0)) := Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
    have e1 : repOp hseed (1 : Fin 5).val = gRep hseed 1 • opE := repOp_pos hseed (by decide)
    have e2 : repOp hseed (2 : Fin 5).val = gRep hseed 2 • opE := repOp_pos hseed (by decide)
    have e3 : repOp hseed (3 : Fin 5).val = gRep hseed 3 • opE := repOp_pos hseed (by decide)
    have e4 : repOp hseed (4 : Fin 5).val = gRep hseed 4 • opE := repOp_pos hseed (by decide)
    rw [e1, e2, e3, e4]
    change 8835156 ≤ Nat.card (orbit (lyH hseed) (repOp hseed 0)) + _ + _ + _ + _
    omega
  have hO : ∀ i, (subO hseed i : Set LyOperator) ⊆ orbit (J hseed) opE := by
    intro i x hx
    rw [subO, Set.Finite.coe_toFinset] at hx
    obtain ⟨g, rfl⟩ := hx
    by_cases hi : i.val = 0
    · rw [hi, repOp_zero hseed]
      exact ⟨g, rfl⟩
    · rw [repOp_pos hseed hi]
      refine ⟨(g : J hseed) * gRep hseed i.val, ?_⟩
      change ((g : J hseed) * gRep hseed i.val) • opE = (g : J hseed) • gRep hseed i.val • opE
      rw [mul_smul]
  have hJ : Nat.card (J hseed) = 8835156 * 5859000000 := by rw [card_J_S hseed]
  obtain ⟨h1, h2, h3, h4, h5⟩ := squeeze opE (lyH hseed) (lyH_le_stab hseed) hJ (card_lyH_ge hseed) (by norm_num) (subO hseed) hO
    hd hsum
  have h0 : Nat.card (orbit (lyH hseed) opE) = 1 := by
    rw [orbit_opE_eq hseed, Nat.card_unique]
  have e1 : repOp hseed (1 : Fin 5).val = gRep hseed 1 • opE := repOp_pos hseed (by decide)
  have e2 : repOp hseed (2 : Fin 5).val = gRep hseed 2 • opE := repOp_pos hseed (by decide)
  have e3 : repOp hseed (3 : Fin 5).val = gRep hseed 3 • opE := repOp_pos hseed (by decide)
  have e4 : repOp hseed (4 : Fin 5).val = gRep hseed 4 • opE := repOp_pos hseed (by decide)
  rw [Fin.sum_univ_five, card_subO hseed, card_subO hseed, card_subO hseed, card_subO hseed, card_subO hseed, e1, e2, e3, e4]
    at h4
  change Nat.card (orbit (lyH hseed) (repOp hseed 0)) + _ + _ + _ + _ = 8835156 at h4
  rw [repOp_zero hseed, h0] at h4
  refine ⟨⟨h1, h2, h3⟩, h5, hd, h0, ?_, ?_, ?_, ?_⟩ <;> omega

theorem F1
    (hseed : LySeed) :
    stabilizer (J hseed) opE = lyH hseed ∧ Nat.card (lyH hseed) = 5859000000 ∧ Nat.card (orbit (J hseed) opE) = 8835156 :=
  (F1_all hseed).1

end CertificateChecks.KernelLy.Omega

end
