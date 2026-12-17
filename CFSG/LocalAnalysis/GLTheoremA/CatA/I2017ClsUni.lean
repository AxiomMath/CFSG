module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I2017ClsInn
import CFSG.LocalAnalysis.GLTheoremA.CatA.T1428CensusLinearTransport
import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieCompIdxUnitary
import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieCompAlgCore
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatC.KD264LieCompAlgCore

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I2017Cls

open CFSG.Open (StatedSU)
open CFSG.ComponentClassification.OuterAutomorphisms (innAutDerived
  exists_primeFormConjHom_pow_scalar_of_mem_innAutDerived)
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag CFSG.RankThree.PartOne.KCUnitaryModel

theorem uniTwoNoA8_holds : UniTwoNoA8 := by
  intro n d hd _ _ β hmem hβ3 _ hA8
  classical
  have hU : KD264Lie.isUnitaryIdx d.1 := by rw [hd]; trivial
  obtain ⟨r, q', K, hKf, h, hr, hd', hne, ⟨eP⟩⟩ :=
    KD264Lie.exists_primeFormP_mulEquiv_of_isUnitaryIdx hU
  obtain ⟨-, hq'⟩ := TauCeti.LieTypeIndex.twistedA.inj (hd.symm.trans hd')
  have hp2 : q'.p = 2 := by rw [← hq']; rfl
  have hexp : q'.exponent = 1 := by rw [← hq']; rfl
  let θ : (TauCeti.CFSGIndex.lie d).Group ≃* primeFormP h (idGram K (r + 1)) := eP.symm
  let β' : MulAut (primeFormP h (idGram K (r + 1))) := θ.symm.trans (β.trans θ)
  have hβ'mem : β' ∈ innAutDerived (primeFormP h (idGram K (r + 1))) :=
    (CFSG.ComponentClassification.OuterAutomorphisms.mem_innAutDerived_congr θ).2 hmem
  have hβ'3 : β' ^ 3 = 1 := by
    have h3 := map_pow (MulAut.congr θ) β 3
    rw [hβ3, map_one] at h3
    exact h3.symm
  have hq'' : ¬(r + 1 = 3 ∧ q'.p ^ q'.exponent = 2) := by
    rintro ⟨h1, h2⟩
    exact hne ⟨h1, by rw [TauCeti.PrimePower.card_def]; exact h2⟩
  obtain ⟨A, c, -, hA, hβeq⟩ :=
    exists_primeFormConjHom_pow_scalar_of_mem_innAutDerived h isPrimeFormGram_idGram (by omega)
      hq'' hβ'mem hβ'3
  obtain ⟨J, -, hJc, ⟨eJ⟩⟩ := hA8
  have hfix := CFSG.LocalAnalysis.GLTheoremA.map_fixSubgroup θ β
  have hK : CFSG.Open.IsComponentOf (J.map θ.toMonoidHom)
      (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (primeFormConjHom h (idGram K (r + 1)) A)) := by
    have h1 := CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map θ hJc
    rw [← hβeq]
    exact hfix ▸ h1
  have eJK : ↥J ≃* ↥(J.map θ.toMonoidHom) := J.equivMapOfInjective θ.toMonoidHom θ.injective
  have eK : ↥(J.map θ.toMonoidHom) ⧸ Subgroup.center ↥(J.map θ.toMonoidHom) ≃*
      ↥(alternatingGroup (Fin 8)) :=
    (QuotientGroup.congr _ _ eJK (Subgroup.map_center_eq eJK)).symm.trans eJ
  have hpℓ : 3 ≠ q'.p := by rw [hp2]; norm_num
  obtain ⟨dd, hdd, hcase⟩ :=
    CFSG.HardMathSupport.Solomon.Coordinator.LieComp.exists_field_factor_of_component_primeFormConjHom
      (h := h) Nat.prime_three hpℓ A hA _ hK
  rcases hcase with
      ⟨F, hF, hFt, -, hcardF, h4, g, hg, hk⟩ |
      ⟨E, hE, hEt, m, -, hcardE, hm, hne', g, hg, hk⟩ |
      ⟨E, hE, hEt, m, -, hcardE, hm2, -, g, hg, hk⟩
  · let : Field F := hF
    let : Fintype F := hFt
    rw [hp2, hexp, one_mul] at hcardF
    have hdd2 : 2 ≤ dd := by
      by_contra hlt
      have h2 : 2 ^ dd ≤ 2 := by
        calc 2 ^ dd ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 := by norm_num
      rw [hcardF] at h4
      omega
    exact sl_not_alt_eight le_rfl hdd2 hcardF g hg hk eK
  · let : Field E := hE
    let : Fintype E := hEt
    exact su_not_alt_eight (f := dd) (by rw [hp2, hexp, one_mul]) hm hdd hne' hcardE g hg hk
      eK
  · let : Field E := hE
    let : Fintype E := hEt
    rw [hp2, hexp, one_mul] at hcardE
    exact sl_not_alt_eight hm2 (e := 2 * dd) (by omega) hcardE g hg hk eK

end CFSG.LocalAnalysis.GLTheoremA.I2017Cls

end
