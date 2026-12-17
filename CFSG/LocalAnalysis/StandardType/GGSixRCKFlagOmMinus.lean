module

public import CFSG.LocalAnalysis.StandardType.GGSixRCKFlagOmGen

public section

namespace CFSG.StandardType.RCKFlag

open CFSG.Assembly CFSG.Blueprint CFSG.StandardType CFSG.StandardType.RCKC1 CFSG.Open
  CFSG.LieType.Universal

theorem rckFlagIrredW_OmMinus (n g : ℕ) (_hg : 1 ≤ g) :
    FlagIrredW (Spin.spinMatrix (Spin.quadMinus n (GaloisField 2 g)
        (minusCoeffs 2 g).1 (minusCoeffs 2 g).2))
      (some (QuadraticMap.polar (Spin.quadMinus n (GaloisField 2 g)
        (minusCoeffs 2 g).1 (minusCoeffs 2 g).2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact rckFlagIrredW_quadratic (Spin.quadMinus n (GaloisField 2 g)
      (minusCoeffs 2 g).1 (minusCoeffs 2 g).2)
    (fun x hx => (Spin.nondegenerate_polarBilin_quadMinus_of_finite n (GaloisField 2 g)
      (minusCoeffs_irr 2 g)).1 x (fun y => by simpa using hx y))
    (ClassicalPosition.bmstm_hinj n g)

theorem rckFlagCent_OmMinus (n g : ℕ) (hg : 1 ≤ g) :
    FlagCentU (Spin.spinMatrix (Spin.quadMinus n (GaloisField 2 g)
        (minusCoeffs 2 g).1 (minusCoeffs 2 g).2))
      (some (QuadraticMap.polar (Spin.quadMinus n (GaloisField 2 g)
        (minusCoeffs 2 g).1 (minusCoeffs 2 g).2))) :=
  flagCentU_of_irredW _ _ (ClassicalPosition.bmstm_hinj n g)
    (rckFlagIrredW_OmMinus n g hg)

end CFSG.StandardType.RCKFlag
