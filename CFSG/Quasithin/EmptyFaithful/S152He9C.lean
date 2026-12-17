module

public import CFSG.Quasithin.EmptyFaithful.S152He9W
public import CFSG.Quasithin.Background.A3ComponentsCore
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.Quasithin.He9

open CFSG.Open CFSG.Quasithin

namespace W5

theorem A1_perfect : ⁅A1, A1⁆ = A1 := by
  refine perfect_of_simple A1_simple ?_
  obtain ⟨a, b, ha, hb, hab⟩ := A5_nonabelian
  refine ⟨incl1 a, incl1_mem_A1 (mem_A5.2 ha), incl1 b, incl1_mem_A1 (mem_A5.2 hb), ?_⟩
  intro h
  exact hab (incl1_injective (by rw [map_mul, map_mul, h]))

theorem A2_perfect : ⁅A2, A2⁆ = A2 := by
  refine perfect_of_simple A2_simple ?_
  obtain ⟨a, b, ha, hb, hab⟩ := A5_nonabelian
  refine ⟨incl2 a, incl2_mem_A2 (mem_A5.2 ha), incl2 b, incl2_mem_A2 (mem_A5.2 hb), ?_⟩
  intro h
  exact hab (incl2_injective (by rw [map_mul, map_mul, h]))

theorem base_normal : base.Normal := (RegularWreathProduct.rightHom : W5 →* Q2).normal_ker

theorem A1_subnormal : IsSubnormal A1 (⊤ : Subgroup W5) := by
  refine IsSubnormal.step A1_le_base ?_ (IsSubnormal.step le_top ?_ (IsSubnormal.refl _))
  · rw [Subgroup.normal_subgroupOf_iff_le_normalizer A1_le_base, normalizer_A1]
  · have := base_normal
    exact Subgroup.normal_subgroupOf

theorem A2_subnormal : IsSubnormal A2 (⊤ : Subgroup W5) := by
  refine IsSubnormal.step A2_le_base ?_ (IsSubnormal.step le_top ?_ (IsSubnormal.refl _))
  · rw [Subgroup.normal_subgroupOf_iff_le_normalizer A2_le_base, normalizer_A2]
  · have := base_normal
    exact Subgroup.normal_subgroupOf

theorem A1_mem_cComp : A1 ∈ cComp (⊤ : Subgroup W5) := by
  refine ⟨A1_ne_bot, A1_perfect, A1_subnormal, ?_⟩
  intro K hKlt hKne _ hKsub
  have hsub : IsSubnormal K A1 := A3.subnormal_of_le_of_le hKsub hKlt.le le_top
  rcases H13.eq_bot_or_eq_of_subnormal_simple A1_simple hsub with h | h
  · exact hKne h
  · exact hKlt.ne h

theorem A2_mem_cComp : A2 ∈ cComp (⊤ : Subgroup W5) := by
  refine ⟨A2_ne_bot, A2_perfect, A2_subnormal, ?_⟩
  intro K hKlt hKne _ hKsub
  have hsub : IsSubnormal K A2 := A3.subnormal_of_le_of_le hKsub hKlt.le le_top
  rcases H13.eq_bot_or_eq_of_subnormal_simple A2_simple hsub with h | h
  · exact hKne h
  · exact hKlt.ne h

end W5

end CFSG.Quasithin.He9
