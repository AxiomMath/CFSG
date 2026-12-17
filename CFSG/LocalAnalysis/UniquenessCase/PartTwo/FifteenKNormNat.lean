module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeInputs
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormBridge
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormSp
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormOmPlus
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormOmMinus
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormSym
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKNormKlein
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKMcLRep
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKJPrimeSym4
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.HardMathSupport.Solomon.Coordinator.McLaughlinTypesForms
public import CFSG.Quasithin.Background.RealizesFaithful
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open CFSG.Adapters.RankTwoModelTransports
  CFSG.HardMathSupport.Solomon.Coordinator

private theorem s15k_norm_sym_three_card {W : Type} [CommGroup W] {J : Subgroup (MulAut W)}
    {R : Subgroup W} (h : SymmetricNatural J R ⊥ 3) : Nat.card J = 6 ∧ Nat.card R = 4 := by
  have hR : Nat.card R = 4 := by
    rw [s15k_jp_card_eq h s15k_jp_ker_three]
    exact s15k_jp_core_card_three
  obtain ⟨π₁, hπ⟩ := h
  let π : Equiv.Perm (Fin 3) →* ↥J := π₁
  have hinj : Function.Injective π :=
    FFModel.RealizesVia.injective_of_faithful_on s15k_jp_symDn3_faithful hπ
  have hbij : Function.Bijective π := ⟨hinj, hπ.1⟩
  refine ⟨?_, hR⟩
  rw [← Nat.card_congr (Equiv.ofBijective π hbij), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

theorem rNormNat153_holds : RNormNat153 := by
  intro W _ _ hW J R hJR hst hfaith x hx hxJ
  rcases hJR with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨m, hm, h⟩
  · obtain ⟨K, hF, hfin, hcard, hreal⟩ := h
    obtain ⟨e⟩ := s15k_tab_field_two hcard
    exact s15k_norm_nat_of_field e (glCongr_statedSL e n) (fun M _ => by
      rw [GLTheoremA.CatB.statedSL_two_eq_top]
      exact Subgroup.mem_top M) hreal hx hxJ
  · obtain ⟨-, K, hF, hfin, hcard, hreal⟩ := h
    obtain ⟨e⟩ := s15k_tab_field_two hcard
    exact s15k_norm_nat_of_field e (glCongr_statedSp e (n / 2))
      (fun M hM => s15k_norm_sp_zmod2 (n / 2) M hM) hreal hx hxJ
  · obtain ⟨-, K, hF, hfin, hcard, hreal⟩ := h
    obtain ⟨e⟩ := s15k_tab_field_two hcard
    have hmap : (CFSG.MatrixModel.isometryCore (StatedQuadPlus (n / 2) K)).map
        (glCongr (ι := Fin (n / 2) ⊕ Fin (n / 2)) e).toMonoidHom =
        CFSG.MatrixModel.isometryCore (StatedQuadPlus (n / 2) (ZMod 2)) :=
      CFSG.ClassicalInvolution.Upgrade.map_closure_preserving
        (QK := StatedQuadPlus (n / 2) K) (QL := StatedQuadPlus (n / 2) (ZMod 2)) e
        (fun v => CFSG.ClassicalInvolution.Upgrade.statedQuadPlus_comp e v)
    exact s15k_norm_nat_of_field e hmap
      (fun M hM => s15k_norm_omplus_zmod2 (by omega) M hM) hreal hx hxJ
  · obtain ⟨-, K, hF, hfin, b, c, hcard, hpoly, hreal⟩ := h
    obtain ⟨e⟩ := s15k_tab_field_two hcard
    obtain ⟨hb, hc⟩ := bc_of_irred e hpoly
    have hmap : (CFSG.MatrixModel.isometryCore (StatedQuadMinus (n / 2) K b c)).map
        (glCongr (ι := Fin (n / 2 - 1) ⊕ Fin (n / 2 - 1) ⊕ Fin 2) e).toMonoidHom =
        CFSG.MatrixModel.isometryCore (StatedQuadMinus (n / 2) (ZMod 2) 1 1) :=
      CFSG.ClassicalInvolution.Upgrade.map_closure_preserving
        (QK := StatedQuadMinus (n / 2) K b c) (QL := StatedQuadMinus (n / 2) (ZMod 2) 1 1) e
        (fun v => CFSG.ClassicalInvolution.Upgrade.statedQuadMinus_comp e hb hc v)
    exact s15k_norm_nat_of_field e hmap
      (fun M hM => s15k_norm_omminus_zmod2 (by omega) M hM) hreal hx hxJ
  · rcases Nat.lt_or_ge m 5 with h5 | h5
    · interval_cases m
      · obtain ⟨hJ, hR⟩ := s15k_norm_sym_three_card h
        exact s15k_norm_klein_six hst hR hJ hfaith hx
      · obtain ⟨hJ, hR⟩ := s15k_jp_sym4_card h hfaith
        exact s15k_norm_klein_six hst hR hJ hfaith hx
    · obtain ⟨D⟩ := s15k_mcl_nonempty hW hst hfaith
      exact s15k_norm_mcrep D (fun A hA => s15k_norm_sym_range h5 h D A hA) hx hxJ

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
