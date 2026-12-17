module

public import CFSG.Quasithin.Background.G6Basic

public section

namespace CFSG.RankThree.GF2n.Tim79a

open CFSG CFSG.Open CFSG.Quasithin

variable {G : Type} [Group G]

theorem pCore_two_residual_eq_bot [Finite G] (ho : pCore 2 G = ⊥) :
    pCore 2 ↥(pResidual 2 G) = ⊥ := by
  have : (pResidual 2 G).Normal := G6.pResidual_normal_aux 2
  have hR := map_pCore_two_normal (K := pResidual 2 G)
  have hle : (pCore 2 ↥(pResidual 2 G)).map (pResidual 2 G).subtype ≤ pCore 2 G :=
    le_sSup ⟨hR, IsPGroup.map (pCore_isPGroup (p := 2) (G := ↥(pResidual 2 G)))
      (pResidual 2 G).subtype⟩
  rw [ho, le_bot_iff] at hle
  rw [eq_bot_iff]
  intro x hx
  have hxG : (x : G) ∈ Subgroup.map (pResidual 2 G).subtype (pCore 2 ↥(pResidual 2 G)) :=
    Subgroup.mem_map_of_mem _ hx
  rw [hle, Subgroup.mem_bot] at hxG
  rw [Subgroup.mem_bot]
  exact Subtype.ext hxG

end CFSG.RankThree.GF2n.Tim79a
