module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.Setting3
public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.Setup
public import CFSG.Sporadic.Schreier.J4SSylowBase
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.HigherRank.G2Three.Setting3

open Subgroup CFSG.Open CFSG.OddStandard.HigherRank.G2Three.Sec1

theorem nonempty_ext {G : Type} [Group G] [Finite G] {L : Subgroup G} (hS : HRSetting G L)
    (s : Setting3 G L) : Nonempty (Ext s) := by
  classical
  obtain ⟨hLH, -, hHnorm⟩ := Setup.normal_centralizer hS s.t_mem s.t_order
  let X : Subgroup G := L ⊔ (s.H ⊓ Subgroup.centralizer (L : Set G))
  have hRX : s.R ≤ X := s.sylow_R.1
  have hT_normalizes_X : s.T ≤ Subgroup.normalizer (X : Set G) := by
    intro x hx
    have hxH : x ∈ s.H := s.sylow_T.1 hx
    have hxL : x ∈ Subgroup.normalizer (L : Set G) := hHnorm hxH
    have hxH' : x ∈ Subgroup.normalizer (s.H : Set G) := Subgroup.le_normalizer hxH
    have hxCL : x ∈ Subgroup.normalizer (Subgroup.centralizer (L : Set G)) :=
      normalizer_le_normalizer_centralizer_self hxL
    have hxCHL : x ∈ Subgroup.normalizer (s.H ⊓ Subgroup.centralizer (L : Set G) : Subgroup G) :=
      inf_normalizer_le_normalizer_inf (H := s.H) (K := Subgroup.centralizer (L : Set G))
        ⟨hxH', hxCL⟩
    exact inf_normalizer_le_normalizer_sup (H := L)
      (K := s.H ⊓ Subgroup.centralizer (L : Set G)) ⟨hxL, hxCHL⟩
  have hR_le : s.R ≤ s.T ⊓ X := le_inf s.R_le_T hRX
  have hR_eq : s.R = s.T ⊓ X :=
    YamadaG23.sylowIn_eq_of_le (V := X) (P := s.R) (Q := s.T ⊓ X)
      s.sylow_R (IsPGroup.to_inf_left s.sylow_T.2.1) inf_le_right hR_le
  have hT_normalizes_R : s.T ≤ Subgroup.normalizer (s.R : Set G) := by
    intro x hx
    have hxT : x ∈ Subgroup.normalizer (s.T : Set G) := Subgroup.le_normalizer hx
    have hxX : x ∈ Subgroup.normalizer (X : Set G) := hT_normalizes_X hx
    rw [hR_eq, Subgroup.mem_normalizer_iff]
    intro y
    simp only [Subgroup.mem_inf, (Subgroup.mem_normalizer_iff.mp hxT y),
      (Subgroup.mem_normalizer_iff.mp hxX y)]
  have hT_normalizes_cenR : s.T ≤ Subgroup.normalizer (cen s.R : Set G) := by
    intro x hx
    have hxR : x ∈ Subgroup.normalizer (s.R : Set G) := hT_normalizes_R hx
    have hxC : x ∈ Subgroup.normalizer (Subgroup.centralizer (s.R : Set G)) :=
      normalizer_le_normalizer_centralizer_self hxR
    have h := inf_normalizer_le_normalizer_inf (H := s.R)
      (K := Subgroup.centralizer (s.R : Set G)) ⟨hxR, hxC⟩
    simpa only [cen] using h
  let N : Subgroup G := Subgroup.normalizer (cen s.R : Set G)
  have hTN : s.T ≤ N := hT_normalizes_cenR
  have hsub : IsPGroup 2 (s.T.subgroupOf N) := s.sylow_T.2.1.comap_subtype (K := N)
  obtain ⟨P, hPle⟩ := hsub.exists_le_sylow
  let T₁ : Subgroup G := (P : Subgroup ↥N).map N.subtype
  have hsylow : IsSylowIn 2 N T₁ := isSylowIn_map_subtype P
  have hTle : s.T ≤ T₁ := by
    intro x hx
    exact Subgroup.mem_map.mpr
      ⟨⟨x, hTN hx⟩, hPle (by rw [Subgroup.mem_subgroupOf]; exact hx), rfl⟩
  have hN : N = Subgroup.normalizer (cen s.R : Set G) := rfl
  exact ⟨{ T₁ := T₁, sylow := hN ▸ hsylow, T_le := hTle }⟩

end CFSG.OddStandard.HigherRank.G2Three.Setting3
