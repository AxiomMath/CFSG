module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesTensor
public import CFSG.Quasithin.Background.F3Dihedral
public import CFSG.Quasithin.Vol2.GoldschmidtF431UnOutLieFld

public noncomputable section

namespace CFSG.Quasithin.H13.F431.Un.OL

set_option linter.unusedSectionVars false

open Matrix Subgroup CFSG.LocalAnalysis CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.ClassicalGroups.UnitaryFlag
  CFSG.LocalAnalysis.EvenBN.U4 CFSG.QuasithinUnique CFSG.Open CFSG.Quasithin

variable {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 f K) [CharP K 2]

theorem Ssd_A1X_elemAb :
    (∀ a ∈ Ssd h (A1X h) (fStab_A1X h) ⊥, ∀ b ∈ Ssd h (A1X h) (fStab_A1X h) ⊥, a * b = b * a) ∧
      ∀ a ∈ Ssd h (A1X h) (fStab_A1X h) ⊥, a ^ 2 = 1 := by
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := vee_cj_of_mem_Ssd_bot h ha
    obtain ⟨t, ht, rfl⟩ := vee_cj_of_mem_Ssd_bot h hb
    rw [← cj_mul, ← cj_mul, vee_A1X_comm h hs ht]
  · obtain ⟨s, hs, rfl⟩ := vee_cj_of_mem_Ssd_bot h ha
    rw [sq, ← cj_mul, ← sq, vee_A1X_sq h hs, cj_one]

end CFSG.Quasithin.H13.F431.Un.OL
