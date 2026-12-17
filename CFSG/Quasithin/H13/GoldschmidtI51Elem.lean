module

import CFSG.GroupTheory.PCore.OpenTransport
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.A4Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

public section

namespace CFSG.Quasithin.H13.I51

open CFSG.Open CFSG.QuasithinUnique

variable {G : Type} [Group G]

theorem mem_pCoreOf_iff {X : Subgroup G} {x : G} :
    x ∈ pCoreOf 2 X ↔ ∃ y ∈ CFSG.Open.pCore 2 ↥X, (y : G) = x := by
  simp [pCoreOf, Subgroup.mem_map]

theorem le_sylow_of_normalizes [Finite G] {P T N : Subgroup G} (hT : IsSylowTwoOf T P)
    (hN2 : IsPGroup 2 N) (hNP : N ≤ P) (hnorm : ∀ a ∈ P, ∀ n ∈ N, a * n * a⁻¹ ∈ N) :
    N ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N' : Subgroup ↥P := N.subgroupOf P
  have hN'n : N'.Normal := ⟨fun n hn g => by
    simp only [N', Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hnorm g g.2 n hn⟩
  have hN'2 : IsPGroup 2 N' := A4.isPGroup_subgroupOf_of_le hNP hN2
  have := IsPGroup.le_sylow_of_normal hN'2 (A4.toSylow hT)
  intro n hn
  have hn' : (⟨n, hNP hn⟩ : ↥P) ∈ N' := hn
  exact this hn'

end CFSG.Quasithin.H13.I51
