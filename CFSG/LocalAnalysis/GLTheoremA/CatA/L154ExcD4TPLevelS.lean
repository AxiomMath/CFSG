module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.L154ExcTwoPartDefs
import CFSG.LocalAnalysis.StandardType.GGLayerNotExcThreeAtTwoF4
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.InnerCover
import CFSG.LocalAnalysis.StandardType.GGExcSmallCompOrder
import CFSG.HardMathSupport.Timmesfeld.LangTorus.ComponentsExcD4
public import CFSG.HardMathSupport.Solomon.LocalBalance.ScpQuot
public import CFSG.LocalAnalysis.GL83PartI.I_22_5.Setup
public import CFSG.LocalAnalysis.GLTheoremA.CatA.L154ExcLang
public import CFSG.LocalAnalysis.GLTheoremA.CatA.MIPComp
public import CFSG.LocalAnalysis.GLTheoremA.S10.Bridge
public import CFSG.LocalAnalysis.GLTheoremA.S10.Inputs105
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsBeta
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsSetup
public import CFSG.LocalAnalysis.GLTheoremA.S4.ModCore
public import CFSG.LocalAnalysis.GLTheoremA.S6.Lemma62AuxComp
public import CFSG.LocalAnalysis.GLTheoremA.Sec5Setup
public import CFSG.LocalAnalysis.GLTheoremB.Lemma911Proof
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.Basic
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.ExcInnerLang
import CFSG.HardMathSupport.Timmesfeld.LangTorus.CentralizerTrivialPoly
import CFSG.HardMathSupport.Timmesfeld.LangTorus.OuterField
import CFSG.HardMathSupport.Timmesfeld.LangTorus.RigidField
import CFSG.RankThree.Chevalley.SteinbergBID4CentralKernel
import CFSG.RankThree.PartOne.KE.E8D4Family
import CFSG.RankThree.PartOne.KE.SLnShape
import CFSG.RankThree.PartOne.KE.ThreeA1Group
import Certificates.Certificate13660
import Certificates.Certificate1953
import Certificates.Certificate1954
import Certificates.Certificate8117
import CFSG.RankThree.PartOne.KE.TitsFiveCheckInputs

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K155X

open CFSG.Yardstones.Md0ec50421ce4 (catalogIs onLie)
open CFSG.LocalAnalysis.GLTheoremA.S10 (twoPart)
open CFSG.LocalAnalysis.GLTheoremA.FP (fixNum)
open CFSG.ComponentClassification.PerfectAutomorphisms (onCenterQuotient)
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.LieType.AlgebraicGroups
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.HardMathSupport.Solomon.Coordinator.LieComp CFSG.StandardType
  CFSG.StandardType.ExcThreeAtTwo

theorem l154d4tp_odd_center_of_range {C G : Type*} [Group C] [Group G] [Finite C] (f : C →* G)
    {H : Subgroup G} (hH : f.range = H) (hcomm : commutator C = ⊤)
    (hker : f.ker ≤ Subgroup.center C) (hodd : Odd (Nat.card (Subgroup.center C))) :
    Odd (Nat.card (Subgroup.center ↥H)) := by
  subst hH
  have hmap := map_center_of_surjective hcomm f.rangeRestrict f.rangeRestrict_surjective
    (by rwa [MonoidHom.ker_rangeRestrict])
  have hd : Nat.card (Subgroup.center ↥f.range) ∣ Nat.card (Subgroup.center C) := by
    rw [← hmap]
    exact Subgroup.card_map_dvd _ _
  exact Odd.of_dvd_nat hodd hd

section Card

variable
  {τ : Tag} {K : Type} [Field K] [Finite K] {M : Type*} [CommGroup M]
  {χ : Multiplicative (Fin τ.rank → ℤ) →* M}

theorem l154d4tp_odd_card_componentTorus (i : KernelComponent χ) {s : ℕ} (hs : 1 ≤ s)
    (hK : Nat.card K = 2 ^ s) : Odd (Nat.card (componentTorus K χ i)) := by
  have hQ2 : Even (2 ^ s) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  by_contra hT'
  have h2 : 2 ∣ Nat.card (componentTorus K χ i) :=
    even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hT')
  have h2' := SmallCompOrder.prime_dvd_sub_one_of_dvd_card_componentTorus (K := K) i
    Nat.prime_two h2
  rw [hK] at h2'
  exact (Nat.not_even_iff_odd.mpr (Nat.Even.sub_odd Nat.one_le_two_pow hQ2 odd_one))
    (even_iff_two_dvd.mpr h2')

theorem l154d4tp_twoPart_card_componentRootSpan (i : KernelComponent χ) {s : ℕ} (hs : 1 ≤ s)
    (hK : Nat.card K = 2 ^ s) :
    twoPart (Nat.card (componentRootSpan K χ i)) =
      2 ^ (s * (posRoots (componentRoots χ i)).ncard) := by
  obtain ⟨d, c, -, hc0, -, -, hcard⟩ :=
    SmallCompOrder.exists_card_componentRootSpan_counts (K := K) i
  have hQ2 : Even (2 ^ s) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hodd := (l154d4tp_odd_card_componentTorus (K := K) (χ := χ) i hs hK).mul
    (odd_sum_mul_pow_of_even (hK ▸ hQ2) c hc0 (posRoots (componentRoots χ i)).ncard)
  have h : Nat.card (componentRootSpan K χ i) = 2 ^ (s * (posRoots (componentRoots χ i)).ncard) *
      (Nat.card (componentTorus K χ i) * ∑ k ∈ Finset.range
        ((posRoots (componentRoots χ i)).ncard + 1), c k * Nat.card K ^ k) := by
    rw [hcard, hK, ← pow_mul]
    ring
  rw [h]
  exact l154d4tp_twoPart_two_pow_mul_odd hodd

end Card

section LevelS

variable
  {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p₀ : ℕ}

theorem l154d4tp_levelS (S : LangSetup τ L p₀) {a : Fin τ.rank → Lˣ}
    (hT : rootDiagUnit τ a ∈ S.D.torus) (i : KernelComponent (rootCharHom a)) {s : ℕ}
    (hs : 1 ≤ s) (hq : S.D.q = 2 ^ s)
    (hperf : ∀ (K : Type) [Field K] [Finite K], Nat.card K = 2 ^ s →
      Group.IsPerfect ↥(componentRootSpan K (rootCharHom a) i))
    (hcard : (componentRoots (rootCharHom a) i).ncard = 24)
    (hρ : ∀ γ ∈ componentRoots (rootCharHom a) i, S.ρ γ ∈ componentRoots (rootCharHom a) i)
    (hinner : twistInner (componentRoots (rootCharHom a) i) (S.ρ : (Fin τ.rank → ℤ) → _)) :
    Odd (Nat.card (Subgroup.center ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i))) ∧
      twoPart (Nat.card (↥(rationalComponent S.ρ S.Γ (rootCharHom a) i) ⧸
        Subgroup.center ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i))) = 2 ^ (s * 12) ∧
      twoPart (Nat.card ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i)) = 2 ^ (s * 12) := by
  classical
  set Ψ := componentRoots (rootCharHom a) i with hΨ
  have hΨr : IsRootComponent Ψ := isRootComponent_componentRoots (χ := rootCharHom a) i
  have hfin : Ψ.Finite := (finite_setOf_isRoot τ).subset fun β hβ => hΨr.isRoot β hβ
  have horb : componentOrbitLength S.ρ Ψ = 1 :=
    componentOrbitLength_eq_one hfin hρ
  have hinner' : twistInner Ψ ((S.ρ : (Fin τ.rank → ℤ) → _)^[componentOrbitLength S.ρ Ψ]) := by
    rw [horb, Function.iterate_one]
    exact hinner
  obtain ⟨σ, hfinK, hcardK, f, hf1, hker, hf2⟩ := exists_inner_cover S hT i hinner'
  have := hfinK
  rw [horb, pow_one, hq] at hcardK
  have hperf' := hperf ↥(fixSubfield σ) hcardK
  have hN : (posRoots Ψ).ncard = 12 := by
    have := LangRat.ncard_eq_two_mul_posRoots hΨr hfin
    omega
  obtain ⟨u, hu, hCQ⟩ := exists_odd_ggCQ_componentRootSpan i hs hcardK
  have hRf : f.range = rationalComponent S.ρ S.Γ (rootCharHom a) i :=
    le_antisymm (hf2 (Subgroup.isPerfect_iff.1 hperf')) hf1
  have hcomm : commutator ↥(componentRootSpan (fixSubfield σ) (rootCharHom a) i) = ⊤ :=
    Group.isPerfect_def.1 hperf'
  have hZodd : Odd (Nat.card (Subgroup.center ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i))) :=
    l154d4tp_odd_center_of_range f hRf hcomm hker (Odd.of_dvd_nat
      (l154d4tp_odd_card_componentTorus (K := fixSubfield σ) i hs hcardK)
      (SmallCompOrder.card_center_dvd_card_componentTorus (K := fixSubfield σ)
        (χ := rootCharHom a) i))
  have h4 : ggCQ (rationalComponent S.ρ S.Γ (rootCharHom a) i) = 2 ^ (s * 12) * u := by
    have h := ggCQ_map_of_perfect f hker (Group.IsPerfect.top_iff.mpr hperf')
    rw [← MonoidHom.range_eq_map, hRf, ggCQ_top_subgroup] at h
    rw [h, hCQ, hN]
  refine ⟨hZodd, ?_, ?_⟩
  · have h2 : Nat.card (↥(rationalComponent S.ρ S.Γ (rootCharHom a) i) ⧸
        Subgroup.center ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i)) = 2 ^ (s * 12) * u := h4
    rw [h2]
    exact l154d4tp_twoPart_two_pow_mul_odd hu
  · rw [card_eq_ggCQ_mul (rationalComponent S.ρ S.Γ (rootCharHom a) i), h4, mul_assoc]
    exact l154d4tp_twoPart_two_pow_mul_odd (hu.mul hZodd)

end LevelS

end CFSG.LocalAnalysis.GLTheoremA.K155X

end
