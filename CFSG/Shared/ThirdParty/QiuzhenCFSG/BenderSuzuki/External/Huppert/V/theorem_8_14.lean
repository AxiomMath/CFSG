module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection3.Defs
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.V.theorem_8_14

namespace CFSG.BenderSuzuki
universe u

/-- A prime-order subgroup acting fixed-point-freely by conjugation on a
subgroup forces that subgroup to be nilpotent. -/
public theorem proposition102_nilpotent_of_prime_fixedPointFree
    {G : Type u} [Group G] [Finite G]
    (H P : Subgroup G)
    (hPnormH : P ≤ Subgroup.normalizer (H : Set G))
    (hPprime : Nat.Prime (Nat.card P))
    (hfix : subgroupCentralizerIn H P = ⊥) :
    Group.IsNilpotent H := by
  have hPne : P ≠ ⊥ := by
    intro hPbot
    exact hPprime.ne_one (by simp [hPbot])
  obtain ⟨x, hxne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hPne
  have hxneG : (x : G) ≠ 1 := by
    intro h
    apply hxne
    exact Subtype.ext h
  have hfixed : ∀ y : G, y ∈ P → y ≠ 1 →
      Subgroup.centralizer ({y} : Set G) ⊓ H = ⊥ := by
    intro y hyP hyne
    have hyneP : (⟨y, hyP⟩ : P) ≠ 1 := by
      intro h
      exact hyne (congrArg Subtype.val h)
    have hcent := theorem_3_7_elementCentralizer_eq_bot
      H P hPprime hfix ⟨y, hyP⟩ hyneP
    simpa [elementCentralizerIn, inf_comm] using hcent
  exact
    External.thompson_fixedPointFree_conjugation_nilpotent_subgroup
      H P hPnormH ⟨x, x.property, hxneG⟩ hfixed

end CFSG.BenderSuzuki
