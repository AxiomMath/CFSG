module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabThCensusSound
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabThCensusData
public import CFSG.HardMathSupport.Dickson.Sec6.Up34SporAux.ThThree
import Certificates.Kernel.ThCensus.Glue

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Open CFSG.Sporadic.Th CFSG.Blueprint CFSG.Sporadic.Th.Native CFSG.SectionRank.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlpNative
  CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThCent
  CFSG.RankThree.PartTwo.Sec4.Item434SporTh CFSG.HardMathSupport.Dickson.Sec6

@[expose] noncomputable def thS : ↥J :=
  slpJ a b CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative.prog3 11

@[expose] noncomputable def thZ :
    ↥J := ThCent.zJ

@[expose] noncomputable def thU : ↥J :=
  slpJ a b TabThNative.progU 22

section Census


theorem progU_lt : TabThNative.progU.all (Op.lt TabThNative.nU) = true := by decide

theorem rowsMatrix_regsU :
    (TabThNative.regsU ()).size = TabThNative.nU ∧ ∀ r < TabThNative.nU,
      rowsMatrix (TabThNative.regsU ())[r]! = matJ (slpJ a b TabThNative.progU r) :=
  rowsMatrix_slpRows rowsMatrix_seedA rowsMatrix_seedB progU_lt

theorem th_orderOf :
    orderOf thS = 3 ∧ orderOf thZ = 3 ∧ orderOf thU = 3 :=
  ⟨CertificateChecks.KernelThCensus.th_census17305.1, CertificateChecks.KernelThCensus.th_census17305.2.1,
    CertificateChecks.KernelThCensus.th_census17305.2.2.1⟩

theorem th_census (x : ↥J) (hx : orderOf x = 3) :
    ∃ k : ↥J, ∃ c : ↥J, (c = thS ∨ c = thZ ∨ c = thU) ∧ ∃ e : ℕ, (e = 1 ∨ e = 2) ∧
      k * c ^ e * k⁻¹ = x :=
  CertificateChecks.KernelThCensus.th_census17305.2.2.2 x hx

end Census

end CFSG.HardMathSupport.Dickson.I271

end

namespace CFSG.HardMathSupport.Dickson.I271

public theorem th_orders : thS ^ 3 = 1 ∧ thZ ^ 3 = 1 ∧ thU ^ 3 = 1 := by
  obtain ⟨hs, hz, hu⟩ := th_orderOf
  exact ⟨by rw [← hs]; exact pow_orderOf_eq_one _, by rw [← hz]; exact pow_orderOf_eq_one _,
    by rw [← hu]; exact pow_orderOf_eq_one _⟩

end CFSG.HardMathSupport.Dickson.I271
