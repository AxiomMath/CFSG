module

public import CFSG.LocalAnalysis.GLTheoremA.PComp
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels

public section

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.GLTheoremA.KD1426Common

theorem glaPLayer_eq_self {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y}
    (hq : CFSG.Open.IsQuasisimple ↥K) (hcore : GLAPPrimeCore 3 ↥K = ⊥) :
    GLAPLayer 3 K = K := by
  have eK : ↥K ⧸ GLAPPrimeCore 3 ↥K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hcore).trans QuotientGroup.quotientBot
  have hY : CFSG.Open.IsQuasisimple (↥K ⧸ GLAPPrimeCore 3 ↥K) :=
    MovingAround.Lemma1314.openQuasi_of_equiv eK.symm hq
  obtain ⟨hcomp, -, hbarX⟩ := glaPLayer_of_isQuasisimple hY
  have hle : GLAPLayer 3 K ≤ K := hcomp.1
  have h2 := sup_glaPPrimeCoreOf_eq_of_barX_eq_top hle hbarX
  rw [T266U6.tr_coreOf_eq_bot hcore, sup_bot_eq] at h2
  exact h2

theorem pSimple_mulEquiv {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y} {n : ℕ}
    (hcore : GLAPPrimeCore 3 ↥K = ⊥)
    (eK : ↥K ⧸ Subgroup.center ↥K ≃* alternatingGroup (Fin n)) :
    Nonempty (PSimple 3 K ≃* alternatingGroup (Fin n)) := by
  let e1 : PQuot 3 K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hcore).trans QuotientGroup.quotientBot
  let e2 : PSimple 3 K ≃* ↥K ⧸ Subgroup.center ↥K :=
    QuotientGroup.congr (Subgroup.center (PQuot 3 K)) (Subgroup.center ↥K) e1
      (Subgroup.map_center_eq e1)
  exact ⟨e2.trans eK⟩

theorem glaPComponent_self {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y}
    (hq : CFSG.Open.IsQuasisimple ↥K) (hcore : GLAPPrimeCore 3 ↥K = ⊥) :
    GLAPComponent 3 K K := by
  have eK : ↥K ⧸ GLAPPrimeCore 3 ↥K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hcore).trans QuotientGroup.quotientBot
  have hY : CFSG.Open.IsQuasisimple (↥K ⧸ GLAPPrimeCore 3 ↥K) :=
    MovingAround.Lemma1314.openQuasi_of_equiv eK.symm hq
  have h := (glaPLayer_of_isQuasisimple hY).1
  rwa [glaPLayer_eq_self hq hcore] at h

end CFSG.LocalAnalysis.GLTheoremA.KD1426Common

end
