module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8S12Norm
public import CFSG.Sporadic.Schreier.MathieuOddCoreM22
import Certificates.Kernel.Ivk8Norm.Final

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

open Subgroup CFSG CFSG.Blueprint CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Sporadic.Mathieu
  CFSG.Sporadic.Th CFSG.Sporadic.Th.Native

theorem not_sylCfgOf_M22
    {Y : Type} [Group Y] (hY : NativeSporadic.IsSporadic Y .M22) : ¬ SylCfgOf Y := by
  obtain ⟨e⟩ := hY
  exact not_sylCfgOf_of_noThree NativeSporadic.M22 (m := 3465) (by rw [CFSG.Sporadic.Mathieu.card_M22]; norm_num) (by decide)
    KS.Ivk8Norm.Final.m22_noThree e Quasithin.H13.J4.center_M22 m22_mulAut_card

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
