module

public import CFSG.Milestones.ASVolI.F45.F46G2dGeo
public import CFSG.Quasithin.Vol2.GoldschmidtF431TitsGeoBridge
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Ker
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Shared.Milestones.ASVolI.F4_2

public section

namespace CFSG.ASVolI

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.TitsGeo CFSG.Quasithin.F7
  CFSG.Quasithin.RankTwoAmalgam CFSG.Quasithin.RankTwoAmalgam.Completion CFSG.ASVolI.ChF

section Range

variable {G H : Type*} [Group G] [Group H] {f : G →* H}

end Range

variable {α : RankTwoAmalgam.{0}} {Y Yb : Type} [Group Y] [Group Yb]

section Lift

end Lift

section Transfer

variable {β : α.Completion Y} {ι : α.Completion Yb} (hβ : β.IsFaithful) (hι : ι.IsFaithful)

include hβ hι

theorem burnsideF46_g2d_transfer_x_idx {n : ℕ} (hn : 1 ≤ n) (Qb : Subgroup α.G1) (k : ℕ)
    (hi : ∀ q ∈ GPath.nbPaths ι.graph ι.xv n,
      (q.stabPath : Subgroup ι.G0) ⊓ Qb.map (f1 (c := ι)) = ⊥ ∧
        (Qb.map (f1 (c := ι)) ⊔ q.stabPath).relIndex (stv ι ι.xv ⊓ stv ι (q 1)) = k)
    {p : GPath β.graph n} (hp : p ∈ GPath.nbPaths β.graph β.xv n) :
    (p.stabPath : Subgroup β.G0) ⊓ Qb.map (f1 (c := β)) = ⊥ ∧
      (Qb.map (f1 (c := β)) ⊔ p.stabPath).relIndex (stv β β.xv ⊓ stv β (p 1)) = k := by
  obtain ⟨q, hq, e1, e2⟩ := burnsideF46_corr_x hβ hι hn hp
  obtain ⟨h1, h2⟩ := hi q hq
  have rβ : (p.stabPath : Subgroup β.G0) ≤ (f1 (c := β)).range :=
    (GPath.stabPath_le_stabilizer p hp.1).trans (stv_xv_le_range_f1 β)
  have rι : (q.stabPath : Subgroup ι.G0) ≤ (f1 (c := ι)).range :=
    (GPath.stabPath_le_stabilizer q hq.1).trans (stv_xv_le_range_f1 ι)
  have sβ : stv β β.xv ⊓ stv β (p 1) ≤ (f1 (c := β)).range :=
    inf_le_left.trans (stv_xv_le_range_f1 β)
  have sι : stv ι ι.xv ⊓ stv ι (q 1) ≤ (f1 (c := ι)).range :=
    inf_le_left.trans (stv_xv_le_range_f1 ι)
  rw [burnsideF46_inf_map_eq_bot_iff (f1_injective ι hι) rι] at h1
  rw [burnsideF46_relIndex_map_sup (f1_injective ι hι) rι sι] at h2
  rw [burnsideF46_inf_map_eq_bot_iff (f1_injective β hβ) rβ,
    burnsideF46_relIndex_map_sup (f1_injective β hβ) rβ sβ, e1, e2]
  exact ⟨h1, h2⟩

theorem burnsideF46_g2d_transfer_x_card {n : ℕ} (k : ℕ) (hn : 1 ≤ n)
    (hi : ∀ q ∈ GPath.nbPaths ι.graph ι.xv n, Nat.card (q.stabPath : Subgroup ι.G0) = k)
    {p : GPath β.graph n} (hp : p ∈ GPath.nbPaths β.graph β.xv n) :
    Nat.card (p.stabPath : Subgroup β.G0) = k := by
  obtain ⟨q, hq, e1, -⟩ := burnsideF46_corr_x hβ hι hn hp
  have rβ : (p.stabPath : Subgroup β.G0) ≤ (f1 (c := β)).range :=
    (GPath.stabPath_le_stabilizer p hp.1).trans (stv_xv_le_range_f1 β)
  have rι : (q.stabPath : Subgroup ι.G0) ≤ (f1 (c := ι)).range :=
    (GPath.stabPath_le_stabilizer q hq.1).trans (stv_xv_le_range_f1 ι)
  rw [← card_comap_eq_of_le_range (f1_injective β hβ) rβ, e1,
    card_comap_eq_of_le_range (f1_injective ι hι) rι]
  exact hi q hq

end Transfer

section Orbits

theorem burnsideF46_g2d_twoOrb_transfer_l {β : α.Completion Y} {ι : α.Completion Yb}
    (hβ : β.IsFaithful) (hι : ι.IsFaithful) {n : ℕ} (h : burnsideF46_g2d_TwoOrb ι ι.lv n) :
    burnsideF46_g2d_TwoOrb β β.lv n := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hcov, hdisj, hcard⟩ := h
  obtain ⟨h₁, ⟨h₁0, h₁q⟩, -⟩ := (ι.graphCovering hι).lift_path lhat n q₁
    (by rw [hq₁.1]; exact (Θ_lhat ι hι).symm)
  obtain ⟨h₂, ⟨h₂0, h₂q⟩, -⟩ := (ι.graphCovering hι).lift_path lhat n q₂
    (by rw [hq₂.1]; exact (Θ_lhat ι hι).symm)
  have hmem : ∀ {ph : GPath α.graphHat n}, ph 0 = lhat →
      (ι.graphCovering hι).pathMap ph ∈ GPath.nbPaths ι.graph ι.lv n →
      (β.graphCovering hβ).pathMap ph ∈ GPath.nbPaths β.graph β.lv n := by
    intro ph h0 hph
    refine ⟨burnsideF46_pathMap_zero_l β hβ h0, ?_⟩
    rw [(β.graphCovering hβ).noBack_pathMap_iff, ← (ι.graphCovering hι).noBack_pathMap_iff]
    exact hph.2
  have key : ∀ {ph ph' : GPath α.graphHat n}, ph 0 = lhat → ph' 0 = lhat →
      ((β.graphCovering hβ).pathMap ph' ∈
          pathOrbit (stv β β.lv) ((β.graphCovering hβ).pathMap ph) ↔
        (ι.graphCovering hι).pathMap ph' ∈
          pathOrbit (stv ι ι.lv) ((ι.graphCovering hι).pathMap ph)) := fun h0 h0' =>
    (burnsideF46_mem_orbit_iff_l β hβ h0 h0').trans
      (burnsideF46_mem_orbit_iff_l ι hι h0 h0').symm
  have hp₁ := hmem h₁0 (by rw [h₁q]; exact hq₁)
  have hp₂ := hmem h₂0 (by rw [h₂q]; exact hq₂)
  refine ⟨_, hp₁, _, hp₂, ?_, ?_, ?_⟩
  · ext r
    constructor
    · intro hr
      obtain ⟨rh, ⟨rh0, rhr⟩, -⟩ := (β.graphCovering hβ).lift_path lhat n r
        (by rw [hr.1]; exact (Θ_lhat β hβ).symm)
      have hrb : (ι.graphCovering hι).pathMap rh ∈ GPath.nbPaths ι.graph ι.lv n := by
        refine ⟨burnsideF46_pathMap_zero_l ι hι rh0, ?_⟩
        rw [(ι.graphCovering hι).noBack_pathMap_iff, ← (β.graphCovering hβ).noBack_pathMap_iff,
          rhr]
        exact hr.2
      rw [hcov] at hrb
      rw [← rhr]
      rcases hrb with h | h
      · left
        exact (key h₁0 rh0).mpr (by rw [h₁q]; exact h)
      · right
        exact (key h₂0 rh0).mpr (by rw [h₂q]; exact h)
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact smul_mem_nbPaths hp₁ (MulAction.mem_stabilizer_iff.mp hg)
      · exact smul_mem_nbPaths hp₂ (MulAction.mem_stabilizer_iff.mp hg)
  · rw [Set.disjoint_left]
    rintro r ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, hgr⟩
    have h21 : (β.graphCovering hβ).pathMap h₂ ∈
        pathOrbit (stv β β.lv) ((β.graphCovering hβ).pathMap h₁) := by
      refine ⟨g₂⁻¹ * g₁, mul_mem (inv_mem hg₂) hg₁, ?_⟩
      rw [GPath.mul_smul', ← hgr, ← GPath.mul_smul', inv_mul_cancel, GPath.one_smul']
    have h2 := (key h₁0 h₂0).mp h21
    rw [h₁q, h₂q] at h2
    exact Set.disjoint_left.mp hdisj h2 ⟨1, one_mem _, GPath.one_smul' _⟩
  · rw [burnsideF46_card_orbit_l β hβ h₁0, burnsideF46_card_orbit_l β hβ h₂0,
      ← burnsideF46_card_orbit_l ι hι h₁0, ← burnsideF46_card_orbit_l ι hι h₂0, h₁q, h₂q]
    exact hcard

end Orbits

end CFSG.ASVolI
