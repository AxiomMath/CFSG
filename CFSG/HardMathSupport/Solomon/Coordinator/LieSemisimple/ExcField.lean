module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerSimple
public import CFSG.LieType.Chevalley.ExactNormalFormE
import CFSG.LieType.Chevalley.NoncentralNormalSolvable
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.LocalAnalysis.StandardType.GGRecipeFieldExcLangPow
import CFSG.Quasithin.EmptyFaithfulMultiple.G2TwoUnitary
public import CFSG.ClassicalGroups.Unitary.Simple
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LayerCentralFix_3
import CFSG.Shared.LieType.Chevalley.NoncentralNormalSolvable
import CFSG.Shared.Quasithin.EmptyFaithfulMultiple.G2TwoUnitary

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.StandardType.RecipeExcLang
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

private theorem perfectInLayer_of_normal_commutator_quasisimple {S : Type*} [Group S]
    {β : MulAut S} {J : Subgroup S} (hJC : J ≤ fixSubgroup β)
    [(J.subgroupOf (fixSubgroup β)).Normal]
    (hsol : Group.IsSolvable (↥(fixSubgroup β) ⧸ J.subgroupOf (fixSubgroup β)))
    (hDq : CFSG.IsQuasisimple ↥⁅J, J⁆) : PerfectInLayer β := by
  intro P hPC hP
  have hPJ : P ≤ J := perfect_le_of_solvable_quotient hJC hsol hPC hP
  have hPD : P ≤ ⁅J, J⁆ := by
    calc P = ⁅P, P⁆ := hP.symm
      _ ≤ ⁅J, J⁆ := Subgroup.commutator_mono hPJ hPJ
  have hDJ : ⁅J, J⁆ ≤ J := Subgroup.commutator_le_self J
  have : (⁅J, J⁆.subgroupOf J).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (Subgroup.normalizer_commutator_ge_left J J)
  exact hPD.trans
    (le_sSup (isComponentOf_of_normal_normal hDJ hJC inferInstance inferInstance hDq))


variable {K : Type} [Field K] [Finite K]

private theorem perfectInLayer_entrywiseAdjointAut_of_simple (τ : Tag) (σ : K ≃+* K)
    (hs : IsSimpleGroup (adjointGroup τ (fixSubfield σ)))
    (hnc : ∃ x y : adjointGroup τ (fixSubfield σ), x * y ≠ y * x) :
    PerfectInLayer (entrywiseAdjointAut τ σ) := by
  obtain ⟨ι, hι, hJC, hJn, hsol⟩ := LieComp.ExcCopy.exists_fixed_structure τ σ
  let e : adjointGroup τ (fixSubfield σ) ≃* ι.range := MonoidHom.ofInjective hι
  have hJs : IsSimpleGroup ι.range := e.symm.isSimpleGroup
  have hJnc : ∃ x y : ι.range, x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨e x, e y, fun h => hxy (e.injective (by simpa using h))⟩
  exact perfectInLayer_of_normal_quasisimple hJC (Quasithin.H13.S126T2.isQuasisimple_of_simple_nc hJs hJnc) hsol

private theorem perfectInLayer_entrywiseAdjointAut_G2_two (σ : K ≃+* K)
    (hk : Nat.card (fixSubfield σ) = 2) : PerfectInLayer (entrywiseAdjointAut .G2 σ) := by
  obtain ⟨ι, hι, hJC, hJn, hsol⟩ := LieComp.ExcCopy.exists_fixed_structure .G2 σ
  obtain ⟨hDs, hDcard⟩ := QuasithinUnique.Id2519.g2Two_derived hk
  have hDnc : ∃ a b : ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))), a * b ≠ b * a := by
    by_contra hcon
    push Not at hcon
    have : IsSimpleGroup ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))) := hDs
    let _ : CommGroup ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))) :=
      { (inferInstance : Group ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ)))) with
        mul_comm := hcon }
    have hp := IsSimpleGroup.prime_card
      (α := ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))))
    rw [hDcard] at hp
    exact absurd hp (by norm_num)
  let e : ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))) ≃* ↥⁅ι.range, ι.range⁆ :=
    ((commutator ↥(adjointGroup .G2 (fixSubfield σ))).equivMapOfInjective ι hι).trans
      (MulEquiv.subgroupCongr (map_commutator_eq ι))
  have hDq : CFSG.IsQuasisimple ↥⁅ι.range, ι.range⁆ := by
    have : IsSimpleGroup ↥(commutator ↥(adjointGroup .G2 (fixSubfield σ))) := hDs
    refine Quasithin.H13.S126T2.isQuasisimple_of_simple_nc e.symm.isSimpleGroup ?_
    obtain ⟨x, y, hxy⟩ := hDnc
    exact ⟨e x, e y, fun h => hxy (e.injective (by simpa using h))⟩
  have := hJn
  exact perfectInLayer_of_normal_commutator_quasisimple hJC hsol hDq

private theorem perfectInLayer_entrywiseAdjointAut (τ : Tag) (σ : K ≃+* K) :
    PerfectInLayer (entrywiseAdjointAut τ σ) := by
  classical
  by_cases hG : τ = .G2 ∧ Nat.card (fixSubfield σ) = 2
  · obtain ⟨rfl, hk⟩ := hG
    exact perfectInLayer_entrywiseAdjointAut_G2_two σ hk
  · have hk3 : τ = .G2 → 3 ≤ Nat.card (fixSubfield σ) := by
      intro h
      have h2 : 1 < Nat.card (fixSubfield σ) := Finite.one_lt_card
      have : Nat.card (fixSubfield σ) ≠ 2 := fun h' => hG ⟨h, h'⟩
      omega
    obtain ⟨hs, hnc⟩ := LieComp.ExcCopy.isSimpleGroup_adjointGroup_of_perfect τ (fixSubfield σ)
      (LieComp.ExcCopy.isPerfect_adjointGroup τ _ hk3)
    exact perfectInLayer_entrywiseAdjointAut_of_simple τ σ hs hnc

theorem perfectInLayer_exc_field (τ : Tag) {p : ℕ} (hp : p.Prime) (g : adjointGroup τ K)
    (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (hσ : σ ≠ 1) (hσp : σ ^ p = 1)
    (hα : (MulAut.conj g * exactNormalAut τ K a σ 0) ^ p = 1) :
    PerfectInLayer (MulAut.conj g * exactNormalAut τ K a σ 0) := by
  obtain ⟨ψ, hψ⟩ := LocalAnalysis.GLTheoremA.S267.Gen.exists_conj_eq_entrywiseAdjointAut_e6 τ hp g a σ hσ hσp hα
  exact perfectInLayer_of_conj_eq_exc hψ (perfectInLayer_entrywiseAdjointAut τ σ)

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
