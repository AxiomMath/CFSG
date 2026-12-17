module

public import CFSG.GH74.GLS.C3.Layer1.Th2SigStmt
public import CFSG.GH74.GLS.TwoThin.Equivariance
public import CFSG.Foundations.HigherElementaryThompson
import CFSG.Shared.Foundations.HigherElementaryThompson

public section

namespace CFSG.GH74.GLS.Th2Sig8

open Subgroup

variable {G : Type} [Group G]

theorem exists_ne_one [Finite G] {D : Subgroup G} (hD : CFSG.IsElementaryAbelian 2 ↥D)
    (h : 1 ≤ CFSG.pRank 2 ↥D) : ∃ d ∈ D, d ≠ 1 := by
  by_contra hcon
  have hbot : D = ⊥ :=
    (Subgroup.eq_bot_iff_forall D).mpr fun d hd => by_contra fun hd1 => hcon ⟨d, hd, hd1⟩
  have h2 := Th2Sig6.two_pow_le_card hD h
  rw [hbot, Subgroup.card_bot] at h2
  omega

theorem isE_of_card [Finite G] {X B S : Subgroup G} (hB : CFSG.IsElementaryAbelian 2 ↥B)
    (hSB : S ≤ B) (hSX : S ≤ X) {k : ℕ} (hk : Nat.card ↥S = 2 ^ k) : IsE k X S := by
  have hS := RankThree.PartTwo.Sec21.FF84.S4.isEA_of_le hB hSB
  have := hS
  exact ⟨hSX, hS, (CFSG.pRank_eq_of_card_eq_pow one_lt_two hk).ge⟩

theorem mem_normalizer_AG {A D : Subgroup G} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hDA : D ≤ A)
    {q : G} (hq : q ∈ A) : q ∈ normalizer (AG D : Set G) := by
  have key : ∀ d ∈ D, ∀ x : G, x ∈ pPrimeCoreOf 2 (centralizer ({d} : Set G)) ↔
      q * x * q⁻¹ ∈ pPrimeCoreOf 2 (centralizer ({d} : Set G)) := by
    intro d hd x
    have hqC : q ∈ centralizer ({d} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hA y (hDA hd) q hq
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

theorem thetaK_le_of_le (k : ℕ) {A B : Subgroup G} (hBA : B ≤ A) : thetaK k B ≤ thetaK k A :=
  iSup₂_le fun D hD => le_iSup₂_of_le D ⟨hD.1.trans hBA, hD.2.1, hD.2.2⟩ le_rfl

theorem AG_le_thetaK [Finite G] {k : ℕ} (hk : 1 ≤ k) {A B D : Subgroup G}
    (hA : CFSG.IsElementaryAbelian 2 ↥A) (hbal : IsKBal k A) (hB : IsE (k + 1) A B)
    (hD : IsE k A D) : AG D ≤ thetaK k B := by
  obtain ⟨hBA, hBe, hBr⟩ := hB
  obtain ⟨d, hdD, hd1⟩ := exists_ne_one hD.2.1 (hk.trans hD.2.2)
  have hcop : Nat.Coprime 2 (Nat.card ↥(AG D)) := Th2Sig6.coprime_card_AG hdD hd1
  have hnorm : B ≤ normalizer (AG D : Set G) := fun q hq =>
    mem_normalizer_AG (fun a ha b hb => LocalAnalysis.RankThreeUC.S15.GN15.FFO.elem_mul_comm hA ha hb) hD.1 (hBA hq)
  have hBe' : CFSG.Open.IsElemAbelian 2 B :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 2 B).mp hBe
  have hlarge : 2 ^ (k + 1) ≤ Nat.card ↥B := Th2Sig6.two_pow_le_card hBe hBr
  have hgen := CFSG.SignalizerFunctor.Helpers.elementary_abelian_centralizer_generation 2 k
    Nat.prime_two B (AG D) hBe' hlarge hnorm hcop
  rw [← hgen]
  refine iSup₂_le fun S hS => ?_
  obtain ⟨hSB, hScard⟩ := hS
  have hSE : IsE k B S := isE_of_card hBe hSB hSB hScard
  refine le_trans ?_ (le_iSup₂_of_le S hSE le_rfl)
  refine Th2Sig6.le_AG fun s hs hs1 => ?_
  exact (inf_le_inf_left (AG D)
    (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hs))).trans
    (hbal D hD s (hBA (hSB hs)) hs1)

end CFSG.GH74.GLS.Th2Sig8

namespace CFSG.GH74.GLS

theorem b_ig_21_8 : B_IG_21_8 := by
  intro G _ _ k hk A B hA hbal hB
  refine le_antisymm (Th2Sig8.thetaK_le_of_le k hB.1) (iSup₂_le fun D hD => ?_)
  exact Th2Sig8.AG_le_thetaK hk hA.2.1 hbal hB hD

end CFSG.GH74.GLS
