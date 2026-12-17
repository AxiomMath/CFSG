module

public import CFSG.Open.LocalVocabulary
import CFSG.RankThree.PartOne.K1214.CycAlg
import CFSG.RankThree.PartOne.S9.Planes.Basic

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem p65r2_isCyclic_center {p : ℕ} (hp : p.Prime) {Q B U : Subgroup G}
    (hQ : IsPGroup p Q) (hBQ : B ≤ Q) (hUQ : U ≤ Q) (hB9 : Nat.card B = p ^ 2)
    (hU : IsElemAbelian p U) (hU9 : Nat.card U = p ^ 2)
    (hmem : ∀ y ∈ centralizer (B : Set G), y ^ p = 1 → y ∈ B) (hBU : B ≠ U) :
    IsCyclic (center Q) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnc
  set Y : Subgroup G := (center Q).map Q.subtype with hY
  have hYQ : Y ≤ Q := map_subtype_le _
  have hYc : ∀ y ∈ Y, ∀ q ∈ Q, q * y = y * q := by
    rintro _ ⟨c, hc, rfl⟩ q hq
    exact congrArg Subtype.val (mem_center_iff.1 hc ⟨q, hq⟩)
  have hYp : IsPGroup p ↥Y := hQ.to_le hYQ
  have hYcomm : ∀ a ∈ Y, ∀ b ∈ Y, a * b = b * a := fun a ha b hb => (hYc a ha b (hYQ hb)).symm
  have hYnc : ¬ IsCyclic ↥Y := fun hc =>
    hnc ((Subgroup.equivMapOfInjective (center Q) Q.subtype Q.subtype_injective).isCyclic.2 hc)
  have key : ∀ B' : Subgroup G, Nat.card B' ≤ p → ∃ y ∈ Y, y ^ p = 1 ∧ y ∉ B' := by
    intro B' hB'
    by_contra hcon
    push Not at hcon
    exact hYnc (CFSG.RankThree.PartOne.K1214.isCyclic_of_torsion_le hp hYp hYcomm hB' hcon)
  obtain ⟨y₁, hy₁Y, hy₁3, hy₁⟩ := key ⊥ (by rw [Subgroup.card_bot]; exact hp.one_lt.le)
  have hy₁1 : y₁ ≠ 1 := fun h1 => hy₁ (Subgroup.mem_bot.2 h1)
  have hy₁c : Nat.card (zpowers y₁) = p := by rw [Nat.card_zpowers, orderOf_eq_prime hy₁3 hy₁1]
  obtain ⟨y₂, hy₂Y, hy₂3, hy₂⟩ := key (zpowers y₁) hy₁c.le
  have hyB : ∀ y ∈ Y, y ^ p = 1 → y ∈ B := fun y hy hy3 =>
    hmem y (mem_centralizer_iff.2 fun b hb => hYc y hy b (hBQ hb)) hy3
  have hcomm : ∀ e ∈ zpowers y₁, e * y₂ = y₂ * e := fun e he =>
    mem_centralizer_singleton_iff.1
      ((zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYcomm y₁ hy₁Y y₂ hy₂Y))) he)
  have hV9 : Nat.card (zpowers y₁ ⊔ zpowers y₂ : Subgroup G) = p ^ 2 := by
    rw [CFSG.RankThree.PartOne.Planes.card_sup_zpowers hp (zpowers y₁) hy₂3 hy₂ hcomm, hy₁c,
      pow_two]
  have hVB : zpowers y₁ ⊔ zpowers y₂ ≤ B :=
    sup_le (zpowers_le.2 (hyB y₁ hy₁Y hy₁3)) (zpowers_le.2 (hyB y₂ hy₂Y hy₂3))
  have hVeq : zpowers y₁ ⊔ zpowers y₂ = B :=
    Subgroup.eq_of_le_of_card_ge hVB (hB9.trans hV9.symm).le
  have hUB : U ≤ B := by
    intro u hu
    refine hmem u (mem_centralizer_iff.2 fun b hb => ?_) (hU.2 u hu)
    rw [← hVeq] at hb
    have hle : zpowers y₁ ⊔ zpowers y₂ ≤ centralizer ({u} : Set G) :=
      sup_le (zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYc y₁ hy₁Y u (hUQ hu)).symm))
        (zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYc y₂ hy₂Y u (hUQ hu)).symm))
    exact mem_centralizer_singleton_iff.1 (hle hb)
  exact hBU (Subgroup.eq_of_le_of_card_ge hUB (hU9.trans hB9.symm).ge).symm

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem rk2_isCyclic_center {Q B U : Subgroup G} (hQ : IsPGroup 3 Q) (hBQ : B ≤ Q)
    (hUQ : U ≤ Q) (hB9 : Nat.card B = 9) (hU : IsElemAbelian 3 U) (hU9 : Nat.card U = 9)
    (hmem : ∀ y ∈ centralizer (B : Set G), y ^ 3 = 1 → y ∈ B) (hBU : B ≠ U) :
    IsCyclic (center Q) := by
  by_contra hnc
  set Y : Subgroup G := (center Q).map Q.subtype with hY
  have hYQ : Y ≤ Q := map_subtype_le _
  have hYc : ∀ y ∈ Y, ∀ q ∈ Q, q * y = y * q := by
    rintro _ ⟨c, hc, rfl⟩ q hq
    exact congrArg Subtype.val (mem_center_iff.1 hc ⟨q, hq⟩)
  have hYp : IsPGroup 3 ↥Y := hQ.to_le hYQ
  have hYcomm : ∀ a ∈ Y, ∀ b ∈ Y, a * b = b * a := fun a ha b hb => (hYc a ha b (hYQ hb)).symm
  have hYnc : ¬ IsCyclic ↥Y := fun hc =>
    hnc ((Subgroup.equivMapOfInjective (center Q) Q.subtype Q.subtype_injective).isCyclic.2 hc)
  have key : ∀ B' : Subgroup G, Nat.card B' ≤ 3 → ∃ y ∈ Y, y ^ 3 = 1 ∧ y ∉ B' := by
    intro B' hB'
    by_contra hcon
    push Not at hcon
    exact hYnc (CFSG.RankThree.PartOne.K1214.isCyclic_of_torsion_le Nat.prime_three hYp hYcomm
      hB' hcon)
  obtain ⟨y₁, hy₁Y, hy₁3, hy₁⟩ := key ⊥ (by simp)
  have hy₁1 : y₁ ≠ 1 := fun h1 => hy₁ (Subgroup.mem_bot.2 h1)
  have hy₁c : Nat.card (zpowers y₁) = 3 := by rw [Nat.card_zpowers, orderOf_eq_prime hy₁3 hy₁1]
  obtain ⟨y₂, hy₂Y, hy₂3, hy₂⟩ := key (zpowers y₁) hy₁c.le
  have hyB : ∀ y ∈ Y, y ^ 3 = 1 → y ∈ B := fun y hy hy3 =>
    hmem y (mem_centralizer_iff.2 fun b hb => hYc y hy b (hBQ hb)) hy3
  have hcomm : ∀ e ∈ zpowers y₁, e * y₂ = y₂ * e := fun e he =>
    mem_centralizer_singleton_iff.1
      ((zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYcomm y₁ hy₁Y y₂ hy₂Y))) he)
  have hV9 : Nat.card (zpowers y₁ ⊔ zpowers y₂ : Subgroup G) = 9 := by
    rw [CFSG.RankThree.PartOne.Planes.card_sup_zpowers Nat.prime_three (zpowers y₁) hy₂3 hy₂ hcomm,
      hy₁c]
  have hVB : zpowers y₁ ⊔ zpowers y₂ ≤ B :=
    sup_le (zpowers_le.2 (hyB y₁ hy₁Y hy₁3)) (zpowers_le.2 (hyB y₂ hy₂Y hy₂3))
  have hVeq : zpowers y₁ ⊔ zpowers y₂ = B :=
    Subgroup.eq_of_le_of_card_ge hVB (by omega)
  have hUB : U ≤ B := by
    intro u hu
    refine hmem u (mem_centralizer_iff.2 fun b hb => ?_) (hU.2 u hu)
    rw [← hVeq] at hb
    have hle : zpowers y₁ ⊔ zpowers y₂ ≤ centralizer ({u} : Set G) :=
      sup_le (zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYc y₁ hy₁Y u (hUQ hu)).symm))
        (zpowers_le.2 (mem_centralizer_singleton_iff.2 (hYc y₂ hy₂Y u (hUQ hu)).symm))
    exact mem_centralizer_singleton_iff.1 (hle hb)
  exact hBU (Subgroup.eq_of_le_of_card_ge hUB (by omega)).symm

end CFSG.LocalAnalysis.RankThreeTheoremC
