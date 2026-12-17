module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84F1Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

private theorem isElemAb2_map {H G : Type} [Group H] [Group G] (ι : H →* G)
    (hι : Function.Injective ι) {U : Subgroup H} {k : ℕ} :
    IsElemAb2 (U.map ι) k ↔ IsElemAb2 U k := by
  constructor
  · intro h
    have : IsMulCommutative (U.map ι) := h.1.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine IsMulCommutative.of_setLike_mul_comm fun a ha b hb => hι ?_
      rw [map_mul, map_mul]
      exact setLike_mul_comm (Subgroup.mem_map_of_mem ι ha) (Subgroup.mem_map_of_mem ι hb)
    · intro x hx
      exact hι (by rw [map_pow, map_one]; exact h.1.2 (ι x) (Subgroup.mem_map_of_mem ι hx))
    · rw [← Subgroup.card_map_of_injective hι, h.2]
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : IsMulCommutative U := h.1.1
      infer_instance
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
      rw [← map_pow, h.1.2 u hu, map_one]
    · rw [Subgroup.card_map_of_injective hι, h.2]

private theorem comap_le_of_map_le {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (hι : Function.Injective ι) {K' : Subgroup G} {P : Subgroup H}
    (h : K' ≤ P.map ι) : K'.comap ι ≤ P := by
  intro x hx
  exact (Subgroup.mem_map_iff_mem hι).mp (h (Subgroup.mem_comap.mp hx))

theorem sec8t84_pmod_subtype {G : Type} [Group G] [Finite G] {Y : Subgroup G}
    {V P F : Subgroup ↥Y} (h : Sec8T84PMod ↥Y V P F) :
    Sec8T84PMod G (V.map Y.subtype) (P.map Y.subtype) (F.map Y.subtype) := by
  let ι : ↥Y →* G := Y.subtype
  have hι : Function.Injective ι := Subgroup.subtype_injective Y
  change Sec8T84PMod G (V.map ι) (P.map ι) (F.map ι)
  refine ⟨?_, Subgroup.map_mono h.V_le, Subgroup.map_mono h.F_le,
    (isElemAb2_map ι hι).mpr h.V_e16, (isElemAb2_map ι hι).mpr h.F_e16,
    fun heq => h.F_ne (Subgroup.map_injective hι heq),
    k1566l2b_normal_subgroupOf_map ι h.V_le h.V_norm, k1566l2b_normal_subgroupOf_map ι h.F_le h.F_norm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective hι, h.card]
  · intro F' hFP hE4
    have hF''P : F'.comap ι ≤ P := comap_le_of_map_le ι hι hFP
    have hEq : (F'.comap ι).map ι = F' :=
      Subgroup.map_comap_eq_self (f := ι) (hFP.trans (Subgroup.map_le_range (f := ι) P))
    have hF''4 : IsElemAb2 (F'.comap ι) 4 := by
      rw [← hEq] at hE4
      exact (isElemAb2_map ι hι).mp hE4
    rcases h.only (F'.comap ι) hF''P hF''4 with hV | hF
    · left
      have := congrArg (Subgroup.map ι) hV
      rwa [hEq] at this
    · right
      have := congrArg (Subgroup.map ι) hF
      rwa [hEq] at this
  · intro F' hFP hE5
    have hF''P : F'.comap ι ≤ P := comap_le_of_map_le ι hι hFP
    have hEq : (F'.comap ι).map ι = F' :=
      Subgroup.map_comap_eq_self (f := ι) (hFP.trans (Subgroup.map_le_range (f := ι) P))
    have hF''5 : IsElemAb2 (F'.comap ι) 5 := by
      rw [← hEq] at hE5
      exact (isElemAb2_map ι hι).mp hE5
    exact h.no32 (F'.comap ι) hF''P hF''5
  · rw [← Subgroup.map_sup V F ι, Subgroup.card_map_of_injective hι, h.J_card]
  · rw [← Subgroup.map_inf V F ι hι, Subgroup.card_map_of_injective hι, h.EF_card]
  · rw [← map_inf_centralizer_eq ι hι P V, h.cent_V]
  · rw [← map_inf_centralizer_eq ι hι P F, h.cent_F]
  · obtain ⟨s, hsP, hsJ, hs_ord, hsp⟩ := h.gen
    refine ⟨ι s, Subgroup.mem_map_of_mem ι hsP, ?_, ?_, ?_⟩
    · intro hsJ'
      rw [← Subgroup.map_sup V F ι] at hsJ'
      exact hsJ ((Subgroup.mem_map_iff_mem hι).mp hsJ')
    · rw [orderOf_injective ι hι s, hs_ord]
    · rw [hsp, Subgroup.map_sup (zpowers s) (V ⊔ F) ι, Subgroup.map_sup V F ι,
        MonoidHom.map_zpowers]

end CFSG.OddStandard.SmallF3.Omega
