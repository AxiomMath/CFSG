module

public import CFSG.Quasithin.MS93.S4A44Base

public section

namespace CFSG.Quasithin.MS93.S4A

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible

section Back

universe u v

variable {A B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)


theorem dist_geo_back {α α' δ : Vtx X} {m : ℕ} (hm : m ≤ X.treeGraph.dist α α')
    (hcδ : X.treeGraph.dist δ (geo X α α' m) = critDist X)
    (hδα : X.treeGraph.dist δ α = critDist X - m) (hmb : m ≤ critDist X) {k : ℕ} (hk : k ≤ m) :
    X.treeGraph.dist δ (geo X α α' k) = critDist X - m + k := by
  have t1 := dist_triangle X δ α (geo X α α' k)
  have t2 := dist_triangle X δ (geo X α α' k) (geo X α α' m)
  rw [dist_geo X (hk.trans hm)] at t1
  rw [dist_geo_geo X hk hm, hcδ] at t2
  omega

theorem vv_le_centralizer_zm (h : Hyp20 X) {α δ : Vtx X} (hδ : IsMVtx X δ)
    (hd : X.treeGraph.dist δ α + 2 < critDist X) :
    Vv X α ≤ Subgroup.centralizer (ZM X δ : Set X.Universal) := by
  refine iSup₂_le fun ρ hρ => ?_
  have hρ' : X.treeGraph.dist α ρ ≤ 2 := hρ
  have hZQ : ZM X δ ≤ Qv X ρ := by
    refine zm_le_qv_of_dist_lt X hδ ?_
    have := dist_triangle X δ α ρ
    omega
  refine le_trans ?_ (Subgroup.centralizer_le hZQ)
  by_cases hρM : IsMVtx X ρ
  · rw [zv_of_isMVtx X hρM]
    exact zm_le_centralizer_qv X h hρM
  · rw [zv_of_not_isMVtx X hρM]
    exact zh_le_centralizer X ρ

end Back

section Mirror

variable {G : Type} [Group G] [Finite G] {M T L : Subgroup G} (h : PUHyp M T L)
include h

theorem eq_of_adj_adj_of_dist_eq_two {u x y w : Vtx (puAmalgam h.le)}
    (hux : (puAmalgam h.le).treeGraph.Adj u x) (hxw : (puAmalgam h.le).treeGraph.Adj x w)
    (huy : (puAmalgam h.le).treeGraph.Adj u y) (hyw : (puAmalgam h.le).treeGraph.Adj y w)
    (huw : (puAmalgam h.le).treeGraph.dist u w = 2) : x = y := by
  have h1 := eq_geo_one _ hux (by rw [dist_eq_one_of_adj _ hxw, huw])
  have h2 := eq_geo_one _ huy (by rw [dist_eq_one_of_adj _ hyw, huw])
  rw [h1, h2]

theorem exists_ltil_mirror (hfull : IsSL3Full M T L) {α α' : Vtx (puAmalgam h.le)}
    (hc : IsCritical (puAmalgam h.le) α α') (hs : IsStraight (puAmalgam h.le) α α') {j : ℕ}
    (hj0 : 0 < j) (hjb : 2 * j < critDist (puAmalgam h.le)) :
    ∃ s ∈ Ltil h.le L (geo (puAmalgam h.le) α α' (2 * j)),
      s • geo (puAmalgam h.le) α α' (2 * j + 2) = geo (puAmalgam h.le) α α' (2 * j - 2) ∧
        s • geo (puAmalgam h.le) α α' (2 * j + 1) = geo (puAmalgam h.le) α α' (2 * j - 1) := by
  have hd : (puAmalgam h.le).treeGraph.dist α α' = critDist (puAmalgam h.le) := hc.2.1
  obtain ⟨k, hk⟩ := ms21_v _ h.hyp20
  obtain ⟨g, hg, hge⟩ := hs j hj0 (by rw [hd]; exact hjb)
  have hM : IsMVtx (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j)) :=
    (isMVtx_geo _ (by omega)).mpr ⟨fun _ => even_two_mul j, fun _ => hc.1⟩
  have hadj1 : (puAmalgam h.le).treeGraph.Adj (geo (puAmalgam h.le) α α' (2 * j))
      (geo (puAmalgam h.le) α α' (2 * j + 1)) := adj_geo _ (by omega)
  have hadj2 : (puAmalgam h.le).treeGraph.Adj (geo (puAmalgam h.le) α α' (2 * j + 1))
      (geo (puAmalgam h.le) α α' (2 * j + 2)) := adj_geo _ (by omega)
  obtain ⟨l, hl, hle⟩ := exists_ltil_smul_eq h hfull hM hadj1 hadj2 hg
  refine ⟨l, hl, hle.trans hge, ?_⟩
  have hls : l • geo (puAmalgam h.le) α α' (2 * j) = geo (puAmalgam h.le) α α' (2 * j) :=
    (mem_stab _).mp (ltil_le_stab h _ hl)
  have hadj3 : (puAmalgam h.le).treeGraph.Adj (geo (puAmalgam h.le) α α' (2 * j - 2))
      (geo (puAmalgam h.le) α α' (2 * j - 1)) := by
    have := adj_geo (puAmalgam h.le) (u := α) (w := α') (i := 2 * j - 2) (by omega)
    rwa [show 2 * j - 2 + 1 = 2 * j - 1 by omega] at this
  have hadj4 : (puAmalgam h.le).treeGraph.Adj (geo (puAmalgam h.le) α α' (2 * j - 1))
      (geo (puAmalgam h.le) α α' (2 * j)) := by
    have := adj_geo (puAmalgam h.le) (u := α) (w := α') (i := 2 * j - 1) (by omega)
    rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this
  apply eq_of_adj_adj_of_dist_eq_two h (u := geo (puAmalgam h.le) α α' (2 * j))
    (w := geo (puAmalgam h.le) α α' (2 * j - 2))
  · rw [← hls]
    exact (adj_smul _ l _ _).mpr hadj1
  · rw [← hle.trans hge]
    exact (adj_smul _ l _ _).mpr hadj2
  · exact hadj4.symm
  · exact hadj3.symm
  · rw [SimpleGraph.dist_comm, dist_geo_geo _ (by omega) (by omega)]
    omega

theorem usup_le_dloc_transport (hfull : IsSL3Full M T L) {α α' : Vtx (puAmalgam h.le)}
    (hc : IsCritical (puAmalgam h.le) α α') (hs : IsStraight (puAmalgam h.le) α α') {j : ℕ}
    (hj : 2 ≤ j) (hjb : 2 * j < critDist (puAmalgam h.le))
    (hle : Usup (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j + 2))
        (geo (puAmalgam h.le) α α' (2 * j + 1)) ≤
      Dloc h.le L (geo (puAmalgam h.le) α α' (2 * j))) :
    Usup (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j - 2))
        (geo (puAmalgam h.le) α α' (2 * j - 3)) ≤
      Dloc h.le L (geo (puAmalgam h.le) α α' (2 * j - 4)) := by
  obtain ⟨s₁, hs₁, hs₁a, hs₁b⟩ := exists_ltil_mirror h hfull hc hs (j := j) (by omega) hjb
  obtain ⟨s₀, hs₀, hs₀a, hs₀b⟩ := exists_ltil_mirror h hfull hc hs (j := j - 1) (by omega)
    (by omega)
  have e₀ : 2 * (j - 1) = 2 * j - 2 := by omega
  have e₂ : 2 * (j - 1) + 2 = 2 * j := by omega
  have e₂' : 2 * (j - 1) - 2 = 2 * j - 4 := by omega
  have e₁ : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
  have e₁' : 2 * (j - 1) - 1 = 2 * j - 3 := by omega
  rw [e₂, e₂'] at hs₀a
  rw [e₁, e₁'] at hs₀b
  rw [e₀] at hs₀
  have hs₀s : s₀ • geo (puAmalgam h.le) α α' (2 * j - 2) = geo (puAmalgam h.le) α α' (2 * j - 2) :=
    (mem_stab _).mp (ltil_le_stab h _ hs₀)
  have e1 : (s₀ * s₁) • geo (puAmalgam h.le) α α' (2 * j + 2) =
      geo (puAmalgam h.le) α α' (2 * j - 2) := by rw [mul_smul, hs₁a, hs₀s]
  have e2 : (s₀ * s₁) • geo (puAmalgam h.le) α α' (2 * j + 1) =
      geo (puAmalgam h.le) α α' (2 * j - 3) := by rw [mul_smul, hs₁b, hs₀b]
  have e3 : (s₀ * s₁) • geo (puAmalgam h.le) α α' (2 * j) =
      geo (puAmalgam h.le) α α' (2 * j - 4) := by
    rw [mul_smul, (mem_stab _).mp (ltil_le_stab h _ hs₁), hs₀a]
  rw [← e1, ← e2, ← e3, usup_smul, dloc_smul h]
  exact Subgroup.map_mono hle

theorem usup_eq_of_le_dloc (hfull : IsSL3Full M T L) {α α' : Vtx (puAmalgam h.le)}
    (hc : IsCritical (puAmalgam h.le) α α') (hs : IsStraight (puAmalgam h.le) α α') {j : ℕ}
    (hj : 2 ≤ j) (hjb : 2 * j ≤ critDist (puAmalgam h.le))
    (hle : Usup (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j))
        (geo (puAmalgam h.le) α α' (2 * j - 1)) ≤
      Dloc h.le L (geo (puAmalgam h.le) α α' (2 * j - 2))) :
    Usup (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j))
        (geo (puAmalgam h.le) α α' (2 * j - 1)) =
      Usup (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j - 4))
        (geo (puAmalgam h.le) α α' (2 * j - 3)) := by
  have hd : (puAmalgam h.le).treeGraph.dist α α' = critDist (puAmalgam h.le) := hc.2.1
  obtain ⟨s, hsL, hsa, hsb⟩ := exists_ltil_mirror h hfull hc hs (j := j - 1) (by omega)
    (by omega)
  have e₀ : 2 * (j - 1) = 2 * j - 2 := by omega
  have e₂ : 2 * (j - 1) + 2 = 2 * j := by omega
  have e₂' : 2 * (j - 1) - 2 = 2 * j - 4 := by omega
  have e₁ : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
  have e₁' : 2 * (j - 1) - 1 = 2 * j - 3 := by omega
  rw [e₂, e₂'] at hsa
  rw [e₁, e₁'] at hsb
  rw [e₀] at hsL
  have hM : IsMVtx (puAmalgam h.le) (geo (puAmalgam h.le) α α' (2 * j - 2)) :=
    (isMVtx_geo _ (by omega)).mpr
      ⟨fun _ => ⟨j - 1, by omega⟩, fun _ => hc.1⟩
  have hcen := dloc_le_centralizer_ltil h hM
  rw [← hsa, ← hsb, usup_smul]
  symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hxs : s * x = x * s := Subgroup.mem_centralizer_iff.mp (hcen (hle hx)) s hsL
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hxs, mul_inv_cancel_right]
    exact hx
  · intro x hx
    refine ⟨x, hx, ?_⟩
    have hxs : s * x = x * s := Subgroup.mem_centralizer_iff.mp (hcen (hle hx)) s hsL
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hxs, mul_inv_cancel_right]

end Mirror

end CFSG.Quasithin.MS93.S4A
