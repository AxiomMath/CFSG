module

public import CFSG.LocalAnalysis.RankThreeTheoremC.ZLayer3Small
public import CFSG.LocalAnalysis.RankThreeTheoremC.ZLayer3SmallAut
public import CFSG.LocalAnalysis.RankThreeTheoremC.ZLayer3Onan
import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.Theorem5_1
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.ThirdParty.QiuzhenCFSG.Glauberman.Theorem5_1

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG CFSG.Open Subgroup

variable {Y : Type} [Group Y] [Finite Y]

theorem exists_generation_of_beta_data (R : Sylow 3 Y) (K : Subgroup Y) [K.Normal] {z : Y}
    (hq : CFSG.Open.IsQuasisimple K) (hkg : CFSG.IsKGroup K) (he : CFSG.twoLocalOddRank K ≤ 3)
    (hcat : IsCatalogGroup (K ⧸ center K)) (hZ : center K ≠ ⊥)
    (hZp : IsPGroup 3 (center K)) (hZc : IsCyclic (center K))
    (hrk : CFSG.Open.pRank 3 (⊤ : Subgroup K) ≤ 3)
    (hzK : z ∈ K) (hzc : ∀ k ∈ K, z * k = k * z) (hzY : z ∈ center Y) (hz3 : orderOf z = 3)
    (hΩ : ∀ c ∈ (R : Subgroup Y) ⊓ centralizer (K : Set Y), orderOf c = 3 → c ∈ zpowers z)
    (hR3 : CFSG.Open.pRank 3 (R : Subgroup Y) = 3)
    {D : Subgroup Y} (hDR : D ≤ R) (hD3 : ∀ x ∈ D, x ^ 3 = 1) (hzD : z ∈ D)
    (hDn : ¬ (R : Subgroup Y) ≤ normalizer (D : Set Y))
    (hList : KFactAlphaListM3) (hSmall : KFactAlphaSmallAut3Card)
    (hOn : KFactAlphaOnan3Comm) (hLift : KFactSL3LiftGen) :
    ∃ A : Subgroup Y, A ≤ (R : Subgroup Y) ∧ CFSG.Open.IsElemAbelian 3 A ∧
      3 ≤ CFSG.Open.pRank 3 A ∧
      closure {k : K | ∃ f ∈ A, f ∉ centralizer (K : Set Y) ∧ f * (k : Y) * f⁻¹ = k} = ⊤ := by
  rcases hList K hq hkg he hcat hZ hZp hZc hrk with e | e | e | e | ⟨d, hd, e⟩
  · exact (false_of_small_automorphism_group R K hq hzK hzc hz3
      (hSmall K hq hZ hZp hZc (Or.inl e)) hΩ (by omega)).elim
  · exact (false_of_small_automorphism_group R K hq hzK hzc hz3
      (hSmall K hq hZ hZp hZc (Or.inr (Or.inl e))) hΩ (by omega)).elim
  · exact (false_of_small_automorphism_group R K hq hzK hzc hz3
      (hSmall K hq hZ hZp hZc (Or.inr (Or.inr e))) hΩ (by omega)).elim
  · exfalso
    obtain ⟨hout, hexp, hcomm⟩ := hOn K hq hZ hZp hZc e
    obtain ⟨hexp', hcomm'⟩ := onan_hypotheses R K hzK hzc hz3 hZp hZc hexp hcomm
    exact hDn (normalizer_of_exponent_three_onan_type R K hout hzK (hDR hzD) hexp' hcomm' hΩ hDR
      hD3 hzD)
  · exact hLift Y R K z d hd hq e hzY hzK hz3 hΩ (by omega)

end CFSG.LocalAnalysis.RankThreeTheoremC
