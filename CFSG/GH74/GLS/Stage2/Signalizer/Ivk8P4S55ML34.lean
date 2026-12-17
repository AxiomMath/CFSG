module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8S12Weak
public import Certificates.Data.GH74.Ivk8Weak
public import CFSG.Certificates.Kernel.ThDemp.OrbCent
public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8P4S55MN1
public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8P4S55MNoP
public import Certificates.Certificate5253
public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8S12L34
public import CFSG.Sporadic.Schreier.PairJ2Cert
public import CFSG.Sporadic.Schreier.PairJ3Cert
import CFSG.Shared.LocalAnalysis.ComponentClassification.PSL3FourExactModel

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

open Subgroup CFSG CFSG.Blueprint CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Sporadic.Th
  CFSG.Sporadic.Th.Native CFSG.GH74.GLS.Stage2.Signalizer.Odd87

theorem noN1_L34
    {Y : Type} [Group Y] (hY : LieModel Y .PSL 3 2 2) {p : ℕ} {b : MulAut Y}
    {R₀ : Subgroup Y} : ¬ N1Config Y p b R₀ := by
  obtain ⟨e⟩ := EvenSporadicStandard.L34Q8.nonempty_equiv_S_of_lieModel hY
  have : Finite Y := Finite.of_equiv _ e.symm.toEquiv
  have hI : ((CFSG.ComponentClassification.PSL3Four.S).subgroupOf
      CFSG.ComponentClassification.PSL3Four.R).map
        ((Cls3.conjIso.trans (MulAut.congr e.symm)).toMonoidHom) = innSub Y := by
    have h1 : ((Cls3.conjIso.trans (MulAut.congr e.symm)).toMonoidHom) =
        (MulAut.congr e.symm).toMonoidHom.comp Cls3.conjIso.toMonoidHom := rfl
    rw [h1, ← Subgroup.map_map, Cls3.map_SR_eq_innSub, map_innSub e.symm]
  have hcY : Subgroup.center Y = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_bot]
    have hz' : e z ∈ Subgroup.center ↥CFSG.ComponentClassification.PSL3Four.S := by
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro g
      have := congrArg e (hz (e.symm g))
      simpa using this
    rw [EvenSporadicStandard.L34Q8.center_S_eq_bot, Subgroup.mem_bot] at hz'
    exact e.injective (by simpa using hz')
  exact noN1_of_noP_aut CFSG.ComponentClassification.PSL3Four.S_le_R
    (Cls3.conjIso.trans (MulAut.congr e.symm)) hI hcY (k := 6)
    (by rw [CFSG.ComponentClassification.PSL3Four.card_S]; norm_num)
    (by rw [CFSG.ComponentClassification.PSL3Four.card_S]; norm_num)
    Certificates.certificate5253.2.2.1

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
