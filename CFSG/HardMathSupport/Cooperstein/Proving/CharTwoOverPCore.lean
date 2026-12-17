module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
import CFSG.LocalAnalysis.QuasithinUnique.CharTwoTransport

public section

namespace CFSG.HardMathSupport.Cooperstein.Proving

variable {G : Type} [Group G]

theorem le_pCoreOf_two_of_normal {Y Q : Subgroup G} (hQY : Q ≤ Y)
    (hQ2 : ∀ q ∈ Q, ∃ k : ℕ, q ^ 2 ^ k = 1)
    (hQc : ∀ y ∈ Y, ∀ q ∈ Q, y * q * y⁻¹ ∈ Q) :
    Q ≤ CFSG.Open.pCoreOf 2 Y := by
  have hN : (Q.subgroupOf Y).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact hQc g.1 g.2 _ hn⟩
  have hP : IsPGroup 2 (Q.subgroupOf Y) := by
    intro n
    obtain ⟨k, hk⟩ := hQ2 (n : G) (Subgroup.mem_subgroupOf.mp n.2)
    exact ⟨k, by ext; simpa using hk⟩
  intro x hx
  have hxY : x ∈ Y := hQY hx
  have hmem : (⟨x, hxY⟩ : Y) ∈ CFSG.Open.pCore 2 Y := by
    exact (le_sSup ⟨hN, hP⟩ : Q.subgroupOf Y ≤ CFSG.pCore 2 Y) (Subgroup.mem_subgroupOf.mpr hx)
  exact Subgroup.mem_map.mpr ⟨_, hmem, rfl⟩

end CFSG.HardMathSupport.Cooperstein.Proving

end
