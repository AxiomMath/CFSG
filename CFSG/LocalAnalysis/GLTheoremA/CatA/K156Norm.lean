module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K156

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem normalizer_of_normalizes_component {p : ℕ} (_hp : p.Prime) {X K Y L : Subgroup G} {g : G}
    (hK : GLAPComponent p X K) (hgX : g ∈ X) (hYX : Y ≤ X) (hYK : Y ≤ K)
    (hLY : GLAPComponent p Y L) (hgL : g ∈ Subgroup.normalizer (L : Set G)) :
    g ∈ Subgroup.normalizer (K : Set G) := by
  rw [mem_normalizer_iff_gLBConj_eq]
  have hK₂ : GLAPComponent p X (GLBConj g K) := by
    have h := glaPComponent_gLBConj hK g
    rwa [gLBConj_eq_of_mem_normalizer (Subgroup.le_normalizer hgX)] at h
  have hLK : L ≤ K := hLY.1.trans hYK
  have hLX : L ≤ X := hLK.trans hK.1
  have hLK₂ : L ≤ GLBConj g K := by
    have h := CFSG.LocalAnalysis.GLTheoremB.gLBConj_mono g hLK
    rwa [gLBConj_eq_of_mem_normalizer hgL] at h
  by_contra hne
  have hbar : barX p X K ≠ barX p X (GLBConj g K) :=
    fun h => hne (glaPComponent_unique hK hK₂ h).symm
  have hcomm : ⁅barX p X K, barX p X (GLBConj g K)⁆ = ⊥ := by
    rcases CFSG.LocalCores.distinct_components_commute
        ((CFSG.isComponent_iff_open _).2 hK.2.2.1)
        ((CFSG.isComponent_iff_open _).2 hK₂.2.2.1) with h | h
    · exact absurd h hbar
    · exact h
  have hLL : ⁅barX p X L, barX p X L⁆ = ⊥ := by
    refine eq_bot_iff.2 ?_
    calc ⁅barX p X L, barX p X L⁆ ≤ ⁅barX p X K, barX p X (GLBConj g K)⁆ :=
          Subgroup.commutator_mono (MovingAround.Lemma129.barX_mono129 hLK) (MovingAround.Lemma129.barX_mono129 hLK₂)
      _ = ⊥ := hcomm
  have hLLX : ⁅L, L⁆ ≤ GLAPPrimeCoreOf p X :=
    HardMathSupport.Solomon.UniquenessMaximal.Sec7.le_glaPPrimeCoreOf_of_barX_eq_bot (Subgroup.commutator_le_of_le hLX hLX)
      ((barX_commutator p hLX hLX).trans hLL)
  have hcop : Nat.Coprime p (Nat.card (GLAPPrimeCoreOf p X ⊓ Y : Subgroup G)) := by
    refine Nat.Coprime.coprime_dvd_right ?_
      (CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns.card_gLAPPrimeCoreOf_coprime p X)
    exact Subgroup.card_dvd_of_le inf_le_left
  have hTY : GLAPPrimeCoreOf p X ⊓ Y ≤ GLAPPrimeCoreOf p Y := by
    refine HardMathSupport.Solomon.UniquenessMaximal.le_glaPPrimeCoreOf inf_le_right ?_ hcop
    intro a ha n hn
    refine ⟨?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hn.2) (Subgroup.inv_mem _ ha)⟩
    have hnorm := le_normalizer_glaPPrimeCoreOf p X (hYX ha)
    exact (Subgroup.mem_normalizer_iff.1 hnorm n).1 hn.1
  have hLLY : ⁅L, L⁆ ≤ GLAPPrimeCoreOf p Y :=
    le_trans (le_inf hLLX (Subgroup.commutator_le_of_le hLY.1 hLY.1)) hTY
  have hbot : barX p Y L = ⊥ := by
    have h1 : ⁅barX p Y L, barX p Y L⁆ = ⊥ := by
      rw [← barX_commutator p hLY.1 hLY.1]
      exact HardMathSupport.Solomon.UniquenessMaximal.Sec7.barX_eq_bot_of_le hLLY
    have h2 := barX_perfect_of_glaPComponent hLY
    rw [h1] at h2
    exact h2.symm
  have hsub : Subsingleton ↥(barX p Y L) := by
    rw [hbot]
    infer_instance
  exact (not_nontrivial_iff_subsingleton.2 hsub) (ComponentClassification.Quasisimple.nontrivial hLY.2.2.1.2.2)

end CFSG.LocalAnalysis.GLTheoremA.K156

end
