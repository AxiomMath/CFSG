module

public import CFSG.Open.LocalVocabulary

public section

open CFSG.Open
open CFSG.Open

namespace CFSG.RankThreeEvenClassification.Helpers

universe u

theorem pCore_eq_sSup (G : Type u) [Group G] (prime : ℕ) :
    pCore prime G = sSup {subgroup : Subgroup G |
      subgroup.Normal ∧ IsPGroup prime subgroup} :=
  rfl

theorem pCore_normal (G : Type u) [Group G] (prime : ℕ) : (pCore prime G).Normal := by
  rw [pCore_eq_sSup G prime]
  apply Subgroup.sSup_normal
  rintro subgroup ⟨hnormal, _⟩
  exact hnormal

theorem pCore_le_sylow {G : Type u} [Group G] (prime : ℕ) (sylow : Sylow prime G) :
    pCore prime G ≤ sylow := by
  rw [CFSG.pCore_eq_iSup]
  refine iSup_le fun subgroup => iSup_le fun hnormal => iSup_le fun hpgroup => ?_
  have : subgroup.Normal := hnormal
  exact hpgroup.le_sylow_of_normal sylow

theorem pCore_isPGroup (G : Type u) [Group G] (prime : ℕ) :
    IsPGroup prime (pCore prime G) := by
  classical
  let sylow : Sylow prime G := Classical.choice inferInstance
  have hle := pCore_le_sylow prime sylow
  exact sylow.isPGroup.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem charTwoType_local_center_le_core {G : Type u} [Group G] (hchar : IsCharTwoType G)
    (subgroup : Subgroup G) (hlocal : IsTwoLocal subgroup) :
    Subgroup.center subgroup ≤ pCore 2 subgroup := by
  exact (Subgroup.center_le_centralizer (pCore 2 subgroup : Set subgroup)).trans
    (charTwoType_local_centralizer hchar subgroup hlocal)

theorem charTwoType_local_center_isPGroup {G : Type u} [Group G] (hchar : IsCharTwoType G)
    (subgroup : Subgroup G) (hlocal : IsTwoLocal subgroup) :
    IsPGroup 2 (Subgroup.center subgroup) := by
  have hle := charTwoType_local_center_le_core hchar subgroup hlocal
  exact (pCore_isPGroup subgroup 2).of_injective
    (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end CFSG.RankThreeEvenClassification.Helpers
