module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Section10Proposition102Exponent
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Nilpotent
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.CentralizerControl
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ChiefFactors.Proposition12
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.proposition_1_10
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_8.Linear

namespace CFSG
end CFSG
open CFSG

/-!
# Section 10, Proposition 10.2(d--e): Fitting infrastructure

This file contains the source-independent nilpotent core decomposition used
to package the Fitting argument.  The later source-specific centralization
step remains an implication-shaped earlier-book boundary; no conclusion of
Proposition 10.2 is used here.
-/

noncomputable section

namespace CFSG.BenderSuzuki

universe u

/-- A normal nilpotent subgroup is contained in the Fitting subgroup. -/
public theorem proposition102_normal_nilpotent_le_fitting
    {Q : Type u} [Group Q] {N : Subgroup Q}
    (hNnormal : N.Normal) (hNnil : Group.IsNilpotent N) :
    N ≤ fittingSubgroup Q := by
  exact le_sSup ⟨hNnormal, hNnil⟩

/-- If `R` is a normal Sylow `r`-subgroup of `V`, the ambient Fitting
subgroup of `V` splits internally as `R` times its `r'`-core. -/
public theorem proposition102_fitting_internalDirectProduct_of_normal_sylow
    {X : Type u} [Group X] [Finite X]
    {r : ℕ} {V R : Subgroup X}
    (hr : r.Prime)
    (hRV : R ≤ V)
    (hRsyl : theorem4bIsSylowSubgroupOf r R V)
    (hRnormal : (R.subgroupOf V).Normal) :
    ∃ Q : Subgroup X,
      Section2.IsInternalDirectProduct (fittingSubgroupOf V) R Q ∧
      Q = (pPrimeCore r (fittingSubgroupOf V)).map
        (fittingSubgroupOf V).subtype := by
  let : Fact r.Prime := ⟨hr⟩
  let F : Subgroup X := fittingSubgroupOf V
  have hRnil : Group.IsNilpotent R := by
    exact IsPGroup.isNilpotent (by
      rcases hRsyl with ⟨S, hS⟩
      have hSp : IsPGroup r R := by
        rw [hS]
        exact S.isPGroup.map V.subtype
      exact hSp)
  have hRnilV : Group.IsNilpotent (R.subgroupOf V) := by
    exact Group.nilpotent_of_mulEquiv (_h := hRnil)
      (Subgroup.subgroupOfEquivOfLe hRV).symm
  have hRF : R ≤ F := by
    have hRFsubV : R.subgroupOf V ≤ fittingSubgroup V :=
      le_sSup ⟨hRnormal, hRnilV⟩
    simpa [F, fittingSubgroupOf, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.2 hRV] using
      (Subgroup.map_mono (f := V.subtype) hRFsubV)
  have hRsylF : theorem4bIsSylowSubgroupOf r R F :=
    theorem4bIsSylowSubgroupOf_of_between hr hRsyl hRF
      (fittingSubgroupOf_le V)
  rcases hRsylF with ⟨SF, hSF⟩
  have hRFsub : R.subgroupOf F = (SF : Subgroup F) := by
    rw [hSF]
    exact subgroupOf_map_subtype_eq (SF : Subgroup F)
  have hSFnormal : (SF : Subgroup F).Normal :=
    Group.IsNilpotent.sylow_normal
      (OddStandard.HigherRank.YamadaG23.litFit_nilpotent V) r SF
  have hpcore : pCore r F = R.subgroupOf F := by
    exact (lemma104_normal_sylow_eq_pCore hr SF hSFnormal).trans
      hRFsub.symm
  have hprod0 :=
    External.nilpotent_internalDirectProduct_pCore_pPrimeCore r hr
      (OddStandard.HigherRank.YamadaG23.litFit_nilpotent V)
  let QF : Subgroup F := pPrimeCore r F
  let Q : Subgroup X := QF.map F.subtype
  have hprodX := Section9.internalDirectProduct_map_subtype_top_sec9
      (G := X) (C := F) hprod0
  refine ⟨Q, ?_, rfl⟩
  simpa [Q, F, hpcore, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.2 hRF] using hprodX

/-- The A-times-B centralization step in the source Fitting argument is an
implication of the checked nilpotent coprime-action theorem. -/
public theorem proposition102_commutator_eq_bot_of_coprime_centralizer
    {X : Type u} [Group X] [Finite X]
    {r : ℕ} [Fact r.Prime]
    {S R Q : Subgroup X}
    (hSr : IsPGroup r S)
    (hRS : R ≤ S)
    (hQnormS : Q ≤ Subgroup.normalizer (S : Set X))
    (hcop : Nat.Coprime (Nat.card Q) (Nat.card S))
    (hQR : ⁅Q, R⁆ = ⊥)
    (hQCR : Q ≤ Subgroup.centralizer (subgroupCentralizerIn S R : Set X)) :
    ⁅Q, S⁆ = ⊥ := by
  let : Subgroup.Normalizes Q S := ⟨hQnormS⟩
  have hnil : Group.IsNilpotent S := IsPGroup.isNilpotent hSr
  have hR_le_CQ : R ≤ subgroupCentralizerIn S Q := by
    have hQ_le_CR : Q ≤ Subgroup.centralizer (R : Set X) :=
      (Subgroup.commutator_eq_bot_iff_le_centralizer).mp hQR
    have hR_le_CQ' : R ≤ Subgroup.centralizer (Q : Set X) :=
      (Subgroup.le_centralizer_iff (H := Q) (K := R)).mp hQ_le_CR
    intro x hx
    exact ⟨hRS hx, hR_le_CQ' hx⟩
  have hCR_le_CQ : subgroupCentralizerIn S R ≤ subgroupCentralizerIn S Q := by
    have hCR_le_centQ :
        subgroupCentralizerIn S R ≤ Subgroup.centralizer (Q : Set X) :=
      (Subgroup.le_centralizer_iff
        (H := Q) (K := subgroupCentralizerIn S R)).mp hQCR
    intro x hx
    exact ⟨hx.1, hCR_le_centQ hx⟩
  have hfixed :
      fixedPointSubgroup (↥Q) (↥S) =
        (subgroupCentralizerIn S Q).subgroupOf S :=
    fixedPointSubgroup_subgroup_conj_eq_subgroupCentralizerIn S Q hQnormS
  have hC :
      Subgroup.centralizer (fixedPointSubgroup (↥Q) (↥S) : Set S) ≤
        fixedPointSubgroup (↥Q) (↥S) := by
    rw [hfixed]
    intro x hx
    have hx_cent_R : (x : X) ∈ Subgroup.centralizer (R : Set X) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have hyCQ : y ∈ subgroupCentralizerIn S Q := hR_le_CQ hy
      have hySub : (⟨y, hRS hy⟩ : S) ∈
          (subgroupCentralizerIn S Q).subgroupOf S := hyCQ
      have hxy : (⟨y, hRS hy⟩ : S) * x =
          x * ⟨y, hRS hy⟩ :=
        Subgroup.mem_centralizer_iff.mp hx _ hySub
      exact congrArg Subtype.val hxy
    have hxCR : (x : X) ∈ subgroupCentralizerIn S R :=
      ⟨x.2, hx_cent_R⟩
    exact hCR_le_CQ hxCR
  have htriv : ActsTrivially (A := Q) (G := S) :=
    actsTrivially_of_nilpotent_coprime_and_centralizer_fixedPointSubgroup hnil hcop hC
  exact commutator_eq_bot_of_actsTrivially_subgroup_conj S Q hQnormS htriv

end CFSG.BenderSuzuki
