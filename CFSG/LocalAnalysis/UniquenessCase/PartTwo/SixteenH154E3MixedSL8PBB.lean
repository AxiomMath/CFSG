module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenGlue
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2EighteenModOdd
public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.AGLEmbedding.SeitzEqTwo.DescentE
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
public import CFSG.RankThree.PartTwo.KFacts.KS21Mult
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs_4

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

theorem s16h_sl28_seven_dichotomy_of_scalar_data
    (D : Data G) {V L : Subgroup G} (h : Setting16 D ⊥ V L)
    {x : G}
    (hZ0le : wSub ⊥ V h.hyp151.isElemAbelian L ⊓
        conjSubgroup (wSub ⊥ V h.hyp151.isElemAbelian L) x ≤
      wSub ⊥ V h.hyp151.isElemAbelian L ⊓ Subgroup.centralizer (L : Set G))
    (hcard : Nat.card ↥(commSub ⊤ (lBar ⊥ V h.hyp151.isElemAbelian L) ⊓
        fixV (lBar ⊥ V h.hyp151.isElemAbelian L)) = 8)
    (d : MulAut (Vtil ⊥ V h.hyp151.isElemAbelian))
    (hd7 : orderOf d = 7)
    (hfpf : ∀ z ∈ commSub ⊤ (lBar ⊥ V h.hyp151.isElemAbelian L) ⊓
        fixV (lBar ⊥ V h.hyp151.isElemAbelian L), d z = z → z = 1)
    (hstab : ∀ z ∈ imgTil ⊥ V h.hyp151.isElemAbelian
        (wSub ⊥ V h.hyp151.isElemAbelian L ⊓
          conjSubgroup (wSub ⊥ V h.hyp151.isElemAbelian L) x),
        d z ∈ imgTil ⊥ V h.hyp151.isElemAbelian
          (wSub ⊥ V h.hyp151.isElemAbelian L ⊓
            conjSubgroup (wSub ⊥ V h.hyp151.isElemAbelian L) x)) :
    (wSub ⊥ V h.hyp151.isElemAbelian L ⊓
        conjSubgroup (wSub ⊥ V h.hyp151.isElemAbelian L) x = ⊥) ∨
      (wSub ⊥ V h.hyp151.isElemAbelian L ⊓
          conjSubgroup (wSub ⊥ V h.hyp151.isElemAbelian L) x =
        wSub ⊥ V h.hyp151.isElemAbelian L ⊓ Subgroup.centralizer (L : Set G)) := by
  classical
  have hV := h.hyp151.isElemAbelian
  set W := wSub ⊥ V hV L with hWdef
  set C := W ⊓ Subgroup.centralizer (L : Set G) with hCdef
  set Z0 := W ⊓ conjSubgroup W x with hZ0def
  set Zbar : Subgroup (Vtil ⊥ V hV) :=
    commSub ⊤ (lBar ⊥ V hV L) ⊓ fixV (lBar ⊥ V hV L) with hZbardef
  set S : Subgroup (Vtil ⊥ V hV) := imgTil ⊥ V hV Z0 with hSdef
  have hCeq : C = preTil ⊥ V hV Zbar := by
    rw [hCdef, hWdef, hZbardef]
    exact s16h_sl28_pbb_wSub_inf_centralizer_eq_preTil D h
  have hZ0lePre : Z0 ≤ preTil ⊥ V hV Zbar := hCeq ▸ hZ0le
  have hZ0leV : Z0 ≤ V := by
    rw [hZ0def, hWdef]
    exact inf_le_left.trans (preTil_le ⊥ V hV _)
  have hS_le_Zbar : S ≤ Zbar := by
    intro q hq
    rw [hSdef, mem_imgTil] at hq
    obtain ⟨z, hzZ0, rfl⟩ := hq
    have hzC : z.val ∈ C := hZ0le hzZ0
    have hzPre : z.val ∈ preTil ⊥ V hV Zbar := hCeq ▸ hzC
    obtain ⟨y, hyval, hyZ⟩ := (mem_preTil ⊥ V hV Zbar).1 hzPre
    rwa [IntMod.val_injective hyval] at hyZ
  have hcardZ0S : Nat.card ↥Z0 = Nat.card ↥S := by
    have hmap : S = (intSub V hV Z0).map (mkTil ⊥ V hV) := by
      rw [hSdef, imgTil]
    rw [hmap, Subgroup.card_map_of_injective (s16c167_mkTil_bot_injective hV)]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (G := G) hZ0leV).symm.toEquiv
  have hpowZbar : Nat.card ↥Zbar = 2 ^ rk ↥Zbar :=
    card_eq_two_pow (s15_LP_vtil_sq_eq_one ⊥ V hV) Zbar
  have hrkZbar : rk ↥Zbar = 3 := by
    have h2 : 2 ^ rk ↥Zbar = 2 ^ 3 := by
      rw [← hpowZbar, hcard]
      norm_num
    exact Nat.pow_right_injective (by norm_num) h2
  by_cases hZ0bot : Z0 = ⊥
  · exact Or.inl hZ0bot
  · right
    have hSne : S ≠ ⊥ := by
      intro hSbot
      apply hZ0bot
      have hle : Z0 ⊓ V ≤ preTil ⊥ V hV S := le_preTil_imgTil ⊥ V hV Z0
      rw [hSbot, preTil_bot] at hle
      have hZV : Z0 ⊓ V = Z0 := inf_eq_left.mpr hZ0leV
      rw [hZV] at hle
      exact le_bot_iff.mp (by simpa using hle)
    have hSmap : S.map d.toMonoidHom = S := by
      refine Subgroup.eq_of_le_of_card_ge ?_ ?_
      · intro y hy
        rw [Subgroup.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hstab z hz
      · rw [Subgroup.card_map_of_injective d.injective]
    have hfixS : S ⊓ fixV (Subgroup.zpowers d) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hzZ : z ∈ Zbar := hS_le_Zbar hz.1
      have hzf : d z = z :=
        CFSG.Quasithin.mem_fixV_zpowers_iff_apply.mp hz.2
      exact Subgroup.mem_bot.mpr (hfpf z hzZ hzf)
    have hthree : 3 ≤ rk ↥S :=
      s16c167_three_le_rk_of_order_seven (s15_LP_vtil_sq_eq_one ⊥ V hV) hd7 hSmap hfixS hSne
    have hSeqZbar : S = Zbar :=
      eq_of_le_of_rk_le (s15_LP_vtil_sq_eq_one ⊥ V hV) hS_le_Zbar (by omega)
    have hcardZ0 : Nat.card ↥Z0 = 8 := by
      rw [hcardZ0S, hSeqZbar, hcard]
    have hcardPre : Nat.card ↥(preTil ⊥ V hV Zbar) = 8 := by
      rw [s16h_mixed_card_preTil_bot hV Zbar, hcard]
    have hZ0eqPre : Z0 = preTil ⊥ V hV Zbar :=
      Subgroup.eq_of_le_of_card_ge hZ0lePre (by omega)
    exact hZ0eqPre.trans hCeq.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
