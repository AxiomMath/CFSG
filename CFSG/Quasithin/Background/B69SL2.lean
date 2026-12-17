module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.LieType.Simplicity.Classical
public import CFSG.Assembly.GL83LieDefs

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank

namespace B69

noncomputable def statedSLEquivStatedProj {K : Type} [Field K] (hK : Nat.card K = 2) (n : ℕ) :
    ↥(StatedSL n K) ≃* StatedProj (StatedSL n K) :=
  (QuotientGroup.quotientBot (G := ↥(StatedSL n K))).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (RankThree.PartTwo.Sec21.FF79.statedScalars_subgroupOf_card_two hK n).symm)

theorem isSimpleGroup_statedSL_two {K : Type} [Field K] (hK : Nat.card K = 2) {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup ↥(StatedSL n K) := by
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have hmod : IsPSL n 2 1 (StatedProj (StatedSL n K)) := by
    refine ⟨⟨Nat.prime_two, le_rfl, by omega, ?_, ?_⟩, K, inferInstance, hfin, by simpa using hK,
      ⟨MulEquiv.refl _⟩⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
  have := (CFSG.LieType.Simplicity.fam_PSL_simplicity _ n 2 1 hmod).2
  exact (MulEquiv.isSimpleGroup_congr (statedSLEquivStatedProj hK n)).mpr this

end B69

end CFSG.Quasithin
