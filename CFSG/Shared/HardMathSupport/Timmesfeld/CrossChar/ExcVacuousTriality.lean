module

public import CFSG.LieType.Chevalley.GraphFixedData
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I2023Facts
import CFSG.HardMathSupport.Timmesfeld.CrossChar.ExcVacuousTriality
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.Blueprint.Chevalley (TwistTag)
open CFSG.LieType.Chevalley (graphFixedRootGroup fieldActor)

public theorem k148Hold_model {P : Type} [Group P] {q : TauCeti.PrimePower} (hq : q.p = 2)
    (hcat : catalogIs P (CFSG.LocalAnalysis.GLTheoremA.I2023.isTD4Of q)) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = (2 ^ q.exponent) ^ 3 ∧ (∀ c, σ c = c ^ (2 ^ q.exponent)) ∧
      Nonempty (P ≃* graphFixedRootGroup TwistTag.D4 K σ.toRingHom) := by
  obtain ⟨d, hv, hP, ⟨eS⟩⟩ := CFSG.LocalAnalysis.GLTheoremA.CatB.exists_lieIndex hcat
  cases d with
  | trialityD4 q' =>
    have hP' : q'.card = q.card := hP
    obtain ⟨hp2, hn⟩ := i2tHold_pp_eq hq hP'
    obtain ⟨K, _, _, σ, hK, hσ, -, ⟨eC⟩⟩ :=
      CFSG.HardMathSupport.Timmesfeld.CrossChar.exists_catEquiv_trialityD4 q' hv
    rw [hp2, hn] at hK
    simp only [hp2, hn] at hσ
    exact ⟨K, inferInstance, inferInstance, σ, hK, hσ, ⟨eS.trans eC⟩⟩
  | _ => exact hP.elim

end CFSG.LocalAnalysis.GLTheoremA
