module

public import CFSG.LocalAnalysis.UniquenessCase.UC22P22e
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup

variable {G : Type} [Group G] [Finite G]

theorem uc22p22nc_inCalV1_of_good (D : Data G) (h61 : UC6.R6_1 D) {p : ℕ} (hp : p ∈ D.sig)
    {V P : Subgroup G} (hV : InCalV D.M V) (hPM : P ≤ D.M) (hPp : IsPGroup p P)
    (hPc : ¬ IsCyclic P) (hPV : P ⊓ centralizer (V : Set G) = ⊥) : InCalV1 D.M D.T V := by
  have : Fact p.Prime := ⟨(D.sig_prime p hp).1⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hKM : D.M ⊓ centralizer (V : Set G) ≤ D.M := inf_le_left
  have hMK := normalizer_inf_centralizer hV.2.2.1
  have hS : CFSG.ABGLocalTools.IsSylowOf 2 (D.T ⊓ centralizer (V : Set G))
      (D.M ⊓ centralizer (V : Set G)) := by
    have h := D.sylowM.inf_of_le_normalizer hKM hMK
    rwa [← inf_assoc, inf_eq_left.2 D.sylowM.le] at h
  have hPK : P ⊓ (D.M ⊓ centralizer (V : Set G)) = ⊥ := by
    rw [← inf_assoc, inf_eq_left.2 hPM, hPV]
  obtain ⟨X, hXM, hXp, hXnc, hXN⟩ := uc22p22e_frattini_sub hKM hMK hS hPp hPM hPK hPc
  refine ⟨hV, Set.eq_singleton_iff_unique_mem.2 ⟨⟨D.maxLocal, inf_le_left⟩, ?_⟩⟩
  rintro N ⟨hNloc, hNle⟩
  have hNX : N ∈ calMOf X :=
    ⟨hNloc, fun x hx => hNle (Subgroup.mem_inf.2 ⟨hXM hx, hXN hx⟩)⟩
  have h1 : calMOf X = {D.M} := h61 p hp X hXM hXp hXnc
  rw [h1] at hNX
  exact hNX

end CFSG.LocalAnalysis.UniquenessCase.UC22
