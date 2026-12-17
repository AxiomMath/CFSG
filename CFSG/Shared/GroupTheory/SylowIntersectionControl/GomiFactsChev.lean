module

public import CFSG.GroupTheory.SylowIntersectionControl.GomiFactsChev
import CFSG.CGT.PushingUp.BenderBridge
import CFSG.Models.BenderSuzuki
import CFSG.RankThree.PartTwo.Census.Classical.Bridges

namespace CFSG.GroupTheory

public theorem isGomiU3_of_mulEquiv_psu3 {Y : Type} [Group Y] {f : ℕ} (hf : 2 ≤ f)
    (e : Y ≃* CFSG.Open.PSU3 2 f) : IsGomiU3 Y := by
  have hf1 : 1 ≤ f := by omega
  have hmodel : CFSG.Theory.Comparator.PSU3Model f = CFSG.Open.PSU3 2 f :=
    CFSG.Models.benderPSU3Model_eq_psu3 f
  obtain ⟨eSU⟩ := CFSG.CGT.PushingUp.benderBridge_psu (n := f) hf
    (e.trans (MulEquiv.subgroupCongr hmodel.symm))
  let q : TauCeti.PrimePower := ⟨2, f, Nat.prime_two, hf1⟩
  have hv : (TauCeti.LieTypeIndex.twistedA 2 q).Valid := by
    rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
      TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]
    dsimp only
    have hcard : q.card = 2 ^ f := by
      rw [TauCeti.PrimePower.card_def]
    have hpow : 3 ≤ 2 ^ f := by
      calc 3 ≤ 4 := by norm_num
        _ = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    rw [hcard]
    refine ⟨⟨by norm_num, fun _ => hpow⟩, by simp⟩
  have : Fact (Nat.Prime q.p) := ⟨Nat.prime_two⟩
  exact ⟨⟨.twistedA 2 q, hv⟩, ⟨q, rfl, rfl⟩,
    ⟨eSU.trans (CFSG.RankThree.PartTwo.Census.typeTwistedAGroupEquivProjSU 2 q hv).symm⟩⟩

end CFSG.GroupTheory
