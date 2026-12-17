module

public import CFSG.GH74.GLS.TwoThin.Equivariance
public import CFSG.SignalizerFunctorTheorem.Nonsolvable.PrimeTwo
public import CFSG.Foundations.HigherElementaryThompson
public import CFSG.GH74.GLS.C3.Layer1.Th2Defs
import CFSG.Shared.Foundations.HigherElementaryThompson

public section

namespace CFSG.GH74.GLS.Th2Sig6

open Subgroup

variable {G : Type} [Group G]

theorem isE_of_card [Finite G] {A S : Subgroup G} (hA : CFSG.IsElementaryAbelian 2 ↥A)
    (hSA : S ≤ A) {k : ℕ} (hk : Nat.card ↥S = 2 ^ k) : IsE k A S := by
  have hS := RankThree.PartTwo.Sec21.FF84.S4.isEA_of_le hA hSA
  exact ⟨hSA, hS, (CFSG.pRank_eq_of_card_eq_pow one_lt_two hk).ge⟩

theorem exists_sub_card [Finite G] {D : Subgroup G} (hD : CFSG.IsElementaryAbelian 2 ↥D) {k : ℕ}
    (hk : k ≤ CFSG.pRank 2 ↥D) : ∃ S : Subgroup G, S ≤ D ∧ Nat.card ↥S = 2 ^ k := by
  have hdvd : 2 ^ k ∣ Nat.card ↥D := by
    rw [C3.Layer1.Back.card_eq_two_pow_pRank hD]
    exact pow_dvd_pow 2 hk
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  refine ⟨K.map D.subtype, Subgroup.map_subtype_le K, ?_⟩
  rw [Subgroup.card_map_of_injective D.subtype_injective, hK]

theorem exists_ne_one_of_card [Finite G] {S : Subgroup G} {k : ℕ} (hk : 1 ≤ k)
    (hS : Nat.card ↥S = 2 ^ k) : ∃ s ∈ S, s ≠ 1 := by
  have hnt : S ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hS
    have h2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    omega
  obtain ⟨a, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hnt
  exact ⟨a, a.2, fun h => ha1 (Subtype.ext h)⟩

theorem AG_anti {S D : Subgroup G} (h : S ≤ D) : AG D ≤ AG S :=
  le_AG fun _ hd hd1 => AG_le_pPrimeCoreOf (h hd) hd1

theorem pPrimeCoreOf_le {K : Subgroup G} : pPrimeCoreOf 2 K ≤ K := by
  rintro _ ⟨c, -, rfl⟩
  exact c.2

theorem AG_le_centralizer {S : Subgroup G} : AG S ≤ centralizer (S : Set G) := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  by_cases hs1 : s = 1
  · rw [hs1, one_mul, mul_one]
  · exact (Subgroup.mem_centralizer_singleton_iff.mp
      (pPrimeCoreOf_le (AG_le_pPrimeCoreOf hs hs1 hg))).symm

theorem mem_normalizer_AG {D : Subgroup G} {q : G} (hq : ∀ d ∈ D, q * d = d * q) :
    q ∈ normalizer (AG D : Set G) := by
  have key : ∀ d ∈ D, ∀ x : G, x ∈ pPrimeCoreOf 2 (centralizer ({d} : Set G)) ↔
      q * x * q⁻¹ ∈ pPrimeCoreOf 2 (centralizer ({d} : Set G)) := by
    intro d hd x
    have hqC : q ∈ centralizer ({d} : Set G) := Subgroup.mem_centralizer_singleton_iff.mpr (hq d hd)
    exact Subgroup.mem_normalizer_iff.mp
      (TwoThin.mem_normalizer_pPrimeCoreOf (Subgroup.le_normalizer hqC)) x
  rw [Subgroup.mem_normalizer_iff]
  intro x
  simp only [AG, Subgroup.mem_iInf]
  constructor
  · intro hx d hd
    exact (key d hd.1 x).mp (hx d hd)
  · intro hx d hd
    exact (key d hd.1 x).mpr (hx d hd)

theorem AG_inf_centralizer_le {k : ℕ} {A S S' : Subgroup G} (hbal : IsKBal k A) (hS : IsE k A S)
    (hS' : S' ≤ A) : AG S ⊓ centralizer (S' : Set G) ≤ AG S' := by
  refine le_AG fun s hs hs1 => ?_
  exact (inf_le_inf_left (AG S) (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hs))).trans
    (hbal S hS s (hS' hs) hs1)

theorem iSup_Ek_eq_thetaK [Finite G] {k : ℕ} {A : Subgroup G} (hA : CFSG.IsElementaryAbelian 2 ↥A) :
    (⨆ (S : Subgroup G) (_ : S ∈ CFSG.Open.signalizerFunctorEk 2 k A), AG S) = thetaK k A := by
  apply le_antisymm
  · refine iSup₂_le fun S hS => ?_
    exact le_iSup₂_of_le S (isE_of_card hA hS.1 hS.2) le_rfl
  · refine iSup₂_le fun D hD => ?_
    obtain ⟨S, hSD, hScard⟩ := exists_sub_card hD.2.1 hD.2.2
    exact (AG_anti hSD).trans (le_iSup₂_of_le S ⟨hSD.trans hD.1, hScard⟩ le_rfl)

end CFSG.GH74.GLS.Th2Sig6

namespace CFSG.GH74.GLS

open Subgroup

theorem b_ig_21_6_int :
    ∀ (G : Type) [Group G] [Finite G] (k : ℕ), 1 ≤ k → ∀ A : Subgroup G,
      IsE (k + 2) ⊤ A → IsKBal k A → Odd (Nat.card ↥(thetaK k A)) := by
  intro G _ _ k hk A hAE hbal
  obtain ⟨-, hAe, hAr⟩ := hAE
  have hAe' : CFSG.Open.IsElemAbelian 2 A :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 2 A).mp hAe
  have hAcard : 2 ^ (k + 2) ≤ Nat.card ↥A := Th2Sig6.two_pow_le_card hAe hAr
  have hcop : ∀ S ∈ CFSG.Open.signalizerFunctorEk 2 k A, Nat.Coprime 2 (Nat.card ↥(AG S)) := by
    intro S hS
    obtain ⟨s, hsS, hs1⟩ := Th2Sig6.exists_ne_one_of_card hk hS.2
    exact Th2Sig6.coprime_card_AG hsS hs1
  have h := CFSG.SignalizerFunctorTheorem.signalizer_functor_theorem_two G k hk A hAe' hAcard AG
    (fun S _ => Th2Sig6.AG_le_centralizer) hcop
    (fun S hS q hq => Th2Sig6.mem_normalizer_AG fun d hd =>
      LocalAnalysis.RankThreeUC.S15.GN15.FFO.elem_mul_comm hAe hq (hS.1 hd))
    (fun S hS S' hS' => Th2Sig6.AG_inf_centralizer_le hbal (Th2Sig6.isE_of_card hAe hS.1 hS.2) hS'.1)
    (fun S hS => SignalizerFunctorTheorem.mcBrideHypothesisB_two_of_coprime _ (hcop S hS))
  obtain ⟨⟨hcopW, -⟩, -, -, -⟩ := h
  rw [Th2Sig6.iSup_Ek_eq_thetaK hAe] at hcopW
  exact Nat.coprime_two_left.mp hcopW

end CFSG.GH74.GLS
