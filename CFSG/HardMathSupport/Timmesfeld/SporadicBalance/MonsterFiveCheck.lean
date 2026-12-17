module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveLift
import Certificates.Kernel.KDenseP.MonFive
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.AgreeTasks
public import CFSG.YGroups.DCE.MaximalB
public import CFSG.YGroups.Y443.Native.CosetData
public import CFSG.YGroups.Y443.Native.Image

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFive

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.PcRegular
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.PcSylow

theorem normEqs_all :
    agreeAll normEqs = true := by
  have t4 : agreeAll (normEqs.drop 23) = true := CertificateChecks.KernelKDenseP.MonFive.c136111
  have t3 : agreeAll (normEqs.drop 17) = true :=
    agreeAll_drop_split normEqs 17 6 (CertificateChecks.KernelKDenseP.MonFive.c136110) t4
  have t2 : agreeAll (normEqs.drop 11) = true :=
    agreeAll_drop_split normEqs 11 6 (CertificateChecks.KernelKDenseP.MonFive.c136109) t3
  have t1 : agreeAll (normEqs.drop 5) = true :=
    agreeAll_drop_split normEqs 5 6 (CertificateChecks.KernelKDenseP.MonFive.c136108) t2
  have t0 : agreeAll (normEqs.drop 0) = true :=
    agreeAll_drop_split normEqs 0 5 (CertificateChecks.KernelKDenseP.MonFive.c136107) t1
  simpa using t0

theorem fiveRels_holds :
    ∀ r ∈ relSet 5 (pwF 9 fivePw) (cwF 9 fiveCw),
      FreeGroup.lift (fun i : Fin 9 => gw fiveGens[i.val]!) r = 1 :=
  fiveRels CertificateChecks.KernelKDenseP.MonFive.rel_ok

theorem fiveNorm_holds :
    ∀ j < 3, ∀ i < 9, gw fiveNW[j]! * gw fiveGens[i]! * (gw fiveNW[j]!)⁻¹ =
      FreeGroup.lift (fun i : Fin 9 => gw fiveGens[i.val]!) (wordF 9 (fiveNImg[j]!)[i]!) :=
  fiveNorm (CertificateChecks.KernelKDenseP.MonFive.powEqs_ok CertificateChecks.KernelKDenseP.MonFive.rel_ok) normEqs_all

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFive
