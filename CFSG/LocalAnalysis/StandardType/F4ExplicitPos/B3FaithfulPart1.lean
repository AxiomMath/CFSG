module

public import CFSG.LieType.Ree.FaithfulTriangular
import CFSG.ClassicalInvolution.Q3.ModelOddCentralizerGaussUnitary
import CFSG.LieType.SeitzGeneration.HeisTorusU87Arith
import CFSG.ClassicalInvolution.Q3.ModelOddCentralizerGaussBlocks
import CFSG.LieType.CurtisTits.Symplectic
import CFSG.LocalAnalysis.ComponentInitial.BasicFacts
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherScalarSquareSplit
import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerImageCompletion
import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerPreimages
import CFSG.LocalAnalysis.RankThreeEvenClassification.SignalizerRestrictionCompletion
import CFSG.ClassicalInvolution.Models.LinearPairs.Intrinsic
import CFSG.LocalAnalysis.SignalizerFunctor.CoprimeElementaryProjectiveRank
import CFSG.LocalAnalysis.SignalizerFunctor.ElementaryAutomorphismEnd
import CFSG.LocalAnalysis.SignalizerFunctor.FrattiniQuotientActions
import CFSG.LocalAnalysis.SignalizerFunctor.LinearPrimeExtension
import CFSG.LocalAnalysis.SignalizerFunctor.LinearScalarExtension
import CFSG.LocalAnalysis.SignalizerFunctor.MinimalIncomplete
import CFSG.LocalAnalysis.SignalizerFunctor.PGroupFrattini
import CFSG.LocalAnalysis.SignalizerFunctor.RankTransport
import CFSG.LocalAnalysis.SignalizerFunctor.SolvableConjugatePairCore
import CFSG.LocalAnalysis.SignalizerFunctor.SurjectiveSylowLifting
import CFSG.LocalAnalysis.SignalizerFunctor.TwoQuadraticEigenvectorSpan

@[expose] public section

public section

namespace CFSG.StandardType.F4ExplicitPos.B3Faithful

open CFSG.Blueprint.Chevalley CFSG.LieType CFSG.LieType.Chevalley CFSG.LieType.BorelTits
  CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.RootSystem

variable {τ : Tag} {K : Type} [Field K]

def upperSubgroup (τ : Tag) (K : Type) [Field K] : Subgroup (adjointGroup τ K) where
  carrier := {g : adjointGroup τ K | IsUpper (glRep (adjointGroup τ K) g) ∧
    IsUpper (glRep (adjointGroup τ K) g⁻¹)}
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [map_mul]; exact IsUpper.mul hg.1 hh.1
    · show IsUpper (glRep (adjointGroup τ K) ((g * h)⁻¹))
      rw [mul_inv_rev, map_mul]
      exact IsUpper.mul hh.2 hg.2
  one_mem' := ⟨by rw [map_one]; exact isUpper_one, by rw [inv_one, map_one]; exact isUpper_one⟩
  inv_mem' {g} hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem isUpper_of_mem_X
    (S : RootSubgroups τ K) {α : Root τ} (hα : 0 < height α.1)
    {g : adjointGroup τ K} (hg : g ∈ S.X α) : IsUpper (glRep _ g) := by
  intro a b h
  by_cases hab : a = b
  · rw [hab]
  · have h' : ((g : ModGL τ K) : Module.End K (RootModule τ K)) (Finsupp.single b 1) a -
        (Finsupp.single b 1 : RootModule τ K) a ≠ 0 := by
      rwa [Finsupp.single_eq_of_ne hab, sub_zero]
    obtain ⟨k, -, hk⟩ := S.weight_shift α g hg a b h'
    rw [hk]
    exact le_add_of_nonneg_right (nsmul_nonneg (fun j => (IsRoot.height_pos_iff α.2).1 hα j) k)

theorem preservesWeights_of_mem_H
    (S : RootSubgroups τ K) [Finite K] {g : adjointGroup τ K}
    (hg : g ∈ S.toRootGroupData.H) : PreservesWeights (glRep _ g) := by
  obtain ⟨k, hk, rfl⟩ := (RootGroupData.mem_H_iff (D := S.toRootGroupData)).mp hg
  intro a b h
  have := Ree.labelWt_eq_of_monomial k h
  change weylHom τ K k = 1 at hk
  rwa [hk, one_smul] at this

theorem B_le_upperSubgroup
    (S : RootSubgroups τ K) [Finite K] :
    S.toRootGroupData.B ≤ upperSubgroup τ K :=
  sup_le (fun _ hg => ⟨PreservesWeights.isUpper (preservesWeights_of_mem_H S hg),
      PreservesWeights.isUpper (preservesWeights_of_mem_H S (inv_mem hg))⟩)
    (iSup₂_le fun _ hα _ hg => ⟨isUpper_of_mem_X S hα hg, isUpper_of_mem_X S hα (inv_mem hg)⟩)

theorem isUpper_of_mem_B
    (S : RootSubgroups τ K) [Finite K] {g : adjointGroup τ K}
    (hg : g ∈ S.toRootGroupData.B) : IsUpper (glRep _ g) :=
  (B_le_upperSubgroup S hg).1

theorem le_inv_smul_of_fixes
    (S : RootSubgroups τ K) [Finite K] (m : monomialGroup τ K)
    {b : adjointGroup τ K} (hb : b ∈ S.toRootGroupData.B) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h : glRep _ ((m : adjointGroup τ K) * b) (rootVec τ K β) = rootVec τ K β) :
    β ≤ (weylHom τ K m)⁻¹ • β := by
  rw [rootVec_eq_single hβ] at h
  have hne : (glRep _ (m : adjointGroup τ K) * glRep _ b) (Finsupp.single (Sum.inr ⟨β, hβ⟩) 1)
      (Sum.inr ⟨β, hβ⟩) ≠ 0 := by
    rw [← map_mul, h, Finsupp.single_eq_same]
    exact one_ne_zero
  obtain ⟨c, h1, h2⟩ := Ree.exists_apply_ne_zero_of_mul hne
  have e1 : β = weylHom τ K m • labelWt τ c := Ree.labelWt_eq_of_monomial m h1
  have e2 : β ≤ labelWt τ c := isUpper_of_mem_B S hb _ _ h2
  rwa [e1, inv_smul_smul, ← e1]

theorem inv_smul_eq_of_fixes
    (S : RootSubgroups τ K) [Finite K] (m : monomialGroup τ K)
    {b : adjointGroup τ K} (hb : b ∈ S.toRootGroupData.B) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h₁ : glRep _ ((m : adjointGroup τ K) * b) (rootVec τ K β) = rootVec τ K β)
    (h₂ : glRep _ ((m : adjointGroup τ K) * b) (rootVec τ K (-β)) = rootVec τ K (-β)) :
    (weylHom τ K m)⁻¹ • β = β := by
  have e1 := le_inv_smul_of_fixes S m hb hβ h₁
  have e2 := le_inv_smul_of_fixes S m hb (IsRoot.neg hβ) h₂
  rw [smul_neg, neg_le_neg_iff] at e2
  exact le_antisymm e2 e1

theorem raisesHeight_of_mem_X
    (S : RootSubgroups τ K) {s : ℤ} {α : Root τ}
    (hs : 0 < s * height α.1) {g : adjointGroup τ K} (hg : g ∈ S.X α) :
    RaisesHeight s (glRep _ g - 1) := by
  intro a b h
  rw [LinearMap.sub_apply, one_apply_eq_self, sub_apply] at h
  obtain ⟨k, hk, hw⟩ := S.weight_shift α g hg a b h
  have hht : height (labelWt τ a) = height (labelWt τ b) + k * height α.1 := by
    rw [hw]
    simp [height, Finset.sum_add_distrib, Finset.mul_sum]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have := mul_pos hk' hs
  rw [hht, mul_add]
  linarith [show s * (k * height α.1) = k * (s * height α.1) by ring]

end CFSG.StandardType.F4ExplicitPos.B3Faithful
end

end

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_sup_zpowers_of_card {p : ℕ} (hp : p.Prime) {E : Subgroup G}
    (hE : IsElemAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) {z : G} (hzp : z ^ p = 1)
    (hzE : z ∉ E) (hz : ∀ e ∈ E, e * z = z * e) :
    IsElemAbelian p (E ⊔ Subgroup.zpowers z) ∧
      Nat.card (E ⊔ Subgroup.zpowers z : Subgroup G) = p ^ (k + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : z ≠ 1 := fun h => hzE (h ▸ E.one_mem)
  have hcardz : Nat.card (Subgroup.zpowers z) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hzp hz1]
  have hnorm : Subgroup.zpowers z ≤ Subgroup.normalizer (E : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.centralizer_le_normalizer (E : Set G) (Subgroup.mem_centralizer_iff.mpr hz)
  have hdisj : Disjoint E (Subgroup.zpowers z) := by
    rw [Subgroup.disjoint_def]
    intro g hgE hgz
    have : Fact (Nat.card (Subgroup.zpowers z)).Prime := ⟨by rw [hcardz]; exact hp⟩
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card (E.subgroupOf (Subgroup.zpowers z)) with h | h
    · have hg : (⟨g, hgz⟩ : Subgroup.zpowers z) ∈ E.subgroupOf (Subgroup.zpowers z) := hgE
      rw [h] at hg
      exact congrArg Subtype.val (Subgroup.mem_bot.1 hg)
    · exfalso
      have hf : (⟨z, Subgroup.mem_zpowers z⟩ : Subgroup.zpowers z) ∈
          E.subgroupOf (Subgroup.zpowers z) := by
        rw [h]
        trivial
      exact hzE hf
  refine ⟨CFSG.Open.IsElemAbelian.sup_of_commute hE (Quasithin.isElemAbelian_zpowers_of_pow_eq_one hzp) ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact (Commute.zpow_right (hz a ha) n).eq
  · rw [CFSG.GorensteinWalter.card_sup_eq_mul_of_disjoint_of_le_normalizer E _ hnorm hdisj, hk,
      hcardz, pow_succ]

end CFSG.LocalAnalysis.GLTheoremA
