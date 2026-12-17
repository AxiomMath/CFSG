module

public import CFSG.Foundations.Basic
public import CFSG.LieType.Universal.Spin.Forms
import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary
import CFSG.ClassicalInvolution.WeakCT.SpinMinus6Generated
import CFSG.LocalAnalysis.SeitzReduction.OmegaPilotMinusEightBasic
import CFSG.LocalAnalysis.StandardType.GGRootCentralizerOmegaSpin

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.StandardType

public theorem bmsdm_r3m_quasisimple
    (f : ℕ) (β γ : GaloisField 2 f)
    (hirr : ∀ s : GaloisField 2 f, s ^ 2 + β * s + γ ≠ 0) :
    IsQuasisimple (spinGroup (Spin.quadMinus 3 (GaloisField 2 f) β γ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f', hf'1, hfcard⟩ :=
    RankOneXfer.ggCard_eq_two_pow (GaloisField 2 f)
  have hdim : Module.finrank (GaloisField 2 f)
      (Fin (3 - 1) ⊕ Fin (3 - 1) ⊕ Fin 2 → GaloisField 2 f) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  have hts : ∀ U : Submodule (GaloisField 2 f)
      (Fin (3 - 1) ⊕ Fin (3 - 1) ⊕ Fin 2 → GaloisField 2 f),
      Module.finrank (GaloisField 2 f) U = 3 →
        ∃ u ∈ U, (Spin.quadMinus 3 (GaloisField 2 f) β γ) u ≠ 0 :=
    (CFSG.ClassicalGroups.Orthogonal.isMinus_quadMinus (K := GaloisField 2 f) (m := 3)
      (by norm_num) hirr).noTS
  obtain ⟨E, hEfield, hEfin, hEcard, hψ⟩ :=
    CFSG.SeitzReduction.OmegaPilot.nonempty_orthDerived_mulEquiv_statedSU_of_six
      (K := GaloisField 2 f) (R := Spin.quadMinus 3 (GaloisField 2 f) β γ) hfcard
      (Spin.nondegenerate_polarBilin_quadMinus_of_finite 3 (GaloisField 2 f) hirr) hdim hts
  obtain ⟨ψ⟩ := hψ
  have hSU : IsQuasisimple (CFSG.Open.StatedSU 4 (2 ^ f') E) :=
    (Unitary.isQuasisimple_statedSU_of_card (F := E) (p := 2) (f := f') (n := 4) hEcard
      (by norm_num) (by intro h; exact (by norm_num : (4 : ℕ) ≠ 3) (congrArg Prod.fst h))).1
  have hrange : (Spin.spinAction (Spin.quadMinus 3 (GaloisField 2 f) β γ)).range =
      CFSG.RankThree.Classical2.orthDerived (Spin.quadMinus 3 (GaloisField 2 f) β γ) := by
    rw [CFSG.ClassicalInvolution.WeakCT.range_spinAction_quadMinus_three hirr,
      ← CFSG.ClassicalGroups.Orthogonal.commutator_orthogonalGroup_quadMinus_of_two_le
        (by norm_num : 2 ≤ 3) hirr]
  have e1 : spinGroup (Spin.quadMinus 3 (GaloisField 2 f) β γ) ≃*
      CFSG.RankThree.Classical2.orthDerived (Spin.quadMinus 3 (GaloisField 2 f) β γ) :=
    (MonoidHom.ofInjective
      (CFSG.StandardType.RootCentOmega.spinAction_quadMinus_injective hirr)).trans
      (MulEquiv.subgroupCongr hrange)
  exact LocalCores.isQuasisimple_of_mulEquiv (e1.trans ψ).symm hSU

end CFSG.StandardType.ClassicalPosition
