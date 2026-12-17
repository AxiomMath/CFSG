module

public import CFSG.Milestones.ASVolI.F431.BUcDef
public import CFSG.Quasithin.Vol2.GoldschmidtF431UnOutLieMain

public noncomputable section

namespace CFSG.Quasithin.H13.F431.Un.OL

set_option linter.unusedSectionVars false

open Matrix Subgroup CFSG.LocalAnalysis CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.ClassicalGroups.UnitaryFlag
  CFSG.LocalAnalysis.EvenBN.U4 CFSG.QuasithinUnique CFSG.Quasithin.H13.F431.Un

variable {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 f K) [CharP K 2]

end CFSG.Quasithin.H13.F431.Un.OL

namespace CFSG.Quasithin.H13.F431.Un

open Matrix Subgroup CFSG.LocalAnalysis CFSG.LocalAnalysis.ComponentInitial
  CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.EvenBN.U4 CFSG.QuasithinUnique CFSG.Open
  CFSG.Quasithin CFSG.Quasithin.H13.F431 CFSG.Quasithin.H13.F431.Un.OL
  CFSG.Quasithin.H13.F431.D4q.Struct

theorem burnsideF4m_unCenterProp_four_one : burnsideF4m_UnCenterProp 4 1 := by
  intro D _ hD A _
  obtain ⟨K, _, h, _, _, ⟨e⟩, hY⟩ := burnsideF4m_exists_model_yamStd le_rfl hD
  obtain ⟨A', hTD, hP, ⟨L⟩⟩ := exists_unNormalized h hY e A
  have hsup : A'.P1 ⊔ A'.P2 = ⊤ := by
    rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hY.coatom₀.sup_eq_top_of_ne hY.coatom₁ hY.ne
    · rw [h1, h2, sup_comm]
      exact hY.coatom₀.sup_eq_top_of_ne hY.coatom₁ hY.ne
  have hinn := A'.range_conj_le_K hsup
  have := finite_aut h
  obtain ⟨F₂, hF₂⟩ := exists_isSylowTwoOf (FK h A'.K)
  have hsyl := isSylowTwoOf_Ssd_Psy h hinn hF₂
  have hPt := burnsideF4m_Ssd_le_autStab_Pt h hY.coatom₀ hinn hF₂.1
  have hLn := burnsideF4m_Ssd_le_autStab_Ln h hY.coatom₁ hinn hF₂.1
  have hT1 : Ssd h (Psy h) (fStab_Psy h) F₂ ≤ autStab A'.P1 := by
    rcases hP with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    exacts [hPt, hLn]
  have hT2 : Ssd h (Psy h) (fStab_Psy h) F₂ ≤ autStab A'.P2 := by
    rcases hP with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    exacts [hLn, hPt]
  refine burnsideF4m_unCenterConcl_of_kiso L
    (burnsideF4m_unCenterConcl_of_model A' hsyl hT1 hT2 (hinn ⟨z1X h, rfl⟩) ?_)
  intro w hw hc hw1
  obtain ⟨a, ha, φ, hφ, rfl⟩ := burnsideF4m_center_Ssd_le h F₂ w hw hc
  rw [Subgroup.mem_bot] at hφ
  subst hφ
  rw [fa_one, mul_one] at hw1 ⊢
  have ha1 : a ≠ 1 := fun e => hw1 (by rw [e, cj_one])
  rw [burnsideF4m_ZX_eq_of_q2 h rfl ha ha1]
  exact ⟨1, A'.K.one_mem, by rw [one_mul, inv_one, mul_one]⟩

theorem burnsideF4m_unCenterProp_four_all (f : ℕ) : burnsideF4m_UnCenterProp 4 f := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · interval_cases f
    · intro D _ hD
      exact absurd hD.admissible.2.1 (by norm_num)
    · exact burnsideF4m_unCenterProp_four_one
  · exact burnsideF4m_unCenterProp_of_outLie (f431UnOutLieProp_four f hf)

end CFSG.Quasithin.H13.F431.Un
