module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3Model.FiveCStab
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3Model.OrbitCount
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3Model.TableMaps
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.SuborbitFacts

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3Model

open CFSG.EvenSporadicStandard.HNRecog CFSG.EvenSporadicStandard.HNRecog.Section3

private theorem not_shapeC_shapeB {X : Type*} [Group X]
    (hC : IsShapeCentralizerFiveC X) (hB : IsShapeCentralizerFiveB X) : False := by
  have h1 := hC.card_eq
  have h2 := hB.card_eq
  omega

private theorem tab6Set_mem_base {G : Type} [Group G] {a z b z₁ y c : G} {i : Fin 8}
    (hc : c ∈ tab6Set a z b z₁ y i) : c ∈ tab6Base a z y := by
  fin_cases i <;> exact hc.1

private theorem tab6Set_zero_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 0) : HIsA a z b (y * c) :=
  hc.2

private theorem tab6Set_one_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 1) : HIsB z z₁ (y * c) :=
  hc.2

private theorem tab6Set_two_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 2) : orderOf (y * c) = 3 :=
  hc.2

private theorem tab6Set_three_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 3) : orderOf (y * c) = 4 ∧ HIsB z z₁ ((y * c) ^ 2) :=
  hc.2

private theorem tab6Set_four_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 4) : orderOf (y * c) = 4 ∧ HIsA a z b ((y * c) ^ 2) :=
  hc.2

private theorem tab6Set_five_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 5) :
    orderOf (y * c) = 5 ∧ IsShapeCentralizerFiveC ↥(Gx (y * c)) :=
  hc.2

private theorem tab6Set_six_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 6) :
    orderOf (y * c) = 5 ∧ IsShapeCentralizerFiveB ↥(Gx (y * c)) :=
  hc.2

private theorem tab6Set_seven_spec {G : Type} [Group G] {a z b z₁ y c : G}
    (hc : c ∈ tab6Set a z b z₁ y 7) : orderOf (y * c) = 6 ∧ HIsA a z b ((y * c) ^ 3) :=
  hc.2

private theorem orderOf_mul_eq_rowOrd {G : Type} [Group G] {a z b z₁ y c : G}
    (ha : a ∈ Subgroup.center G)
    (hord : orderOf a = 2 ∧ orderOf z = 2 ∧ orderOf b = 2 ∧ orderOf z₁ = 2)
    (hne : a * z ≠ 1) {i : Fin 8} (hc : c ∈ tab6Set a z b z₁ y i) :
    orderOf (y * c) = ![2, 2, 3, 4, 4, 5, 5, 6] i := by
  fin_cases i
  · simpa using
      orderOf_eq_two_of_HIsA ha hord.1 hord.2.1 hord.2.2.1 hne (tab6Set_zero_spec hc)
  · simpa using orderOf_eq_two_of_HIsB hord.2.1 hord.2.2.2 (tab6Set_one_spec hc)
  · simpa using tab6Set_two_spec hc
  · simpa using (tab6Set_three_spec hc).1
  · simpa using (tab6Set_four_spec hc).1
  · simpa using (tab6Set_five_spec hc).1
  · simpa using (tab6Set_six_spec hc).1
  · simpa using (tab6Set_seven_spec hc).1

theorem tab6Set_disjoint {G : Type} [Group G] {a z b z₁ y : G} (ha : a ∈ Subgroup.center G)
    (hord : orderOf a = 2 ∧ orderOf z = 2 ∧ orderOf b = 2 ∧ orderOf z₁ = 2)
    (hnc : ∀ i j : Fin 5, i ≠ j →
      ¬ IsConj (![a, z, a * z, b, z₁] i) (![a, z, a * z, b, z₁] j)) :
    ∀ i j, i ≠ j → Disjoint (tab6Set a z b z₁ y i) (tab6Set a z b z₁ y j) := by
  have hne_az : a * z ≠ 1 :=
    mul_center_ne_one_of_not_conj hord.2.1
      (fun hconj => (hnc 0 1 (by decide)) (by simpa using hconj))
  intro i j hij
  rw [Set.disjoint_left]
  intro c hci hcj
  fin_cases i <;> fin_cases j <;>
    first
      | exact (hij rfl).elim
      | exact absurd
          ((orderOf_mul_eq_rowOrd ha hord hne_az hci).symm.trans
            (orderOf_mul_eq_rowOrd ha hord hne_az hcj)) (by decide)
      | exact not_HIsA_HIsB hnc (tab6Set_zero_spec hci) (tab6Set_one_spec hcj)
      | exact not_HIsA_HIsB hnc (tab6Set_zero_spec hcj) (tab6Set_one_spec hci)
      | exact not_HIsA_HIsB hnc (tab6Set_four_spec hci).2 (tab6Set_three_spec hcj).2
      | exact not_HIsA_HIsB hnc (tab6Set_four_spec hcj).2 (tab6Set_three_spec hci).2
      | exact not_shapeC_shapeB (tab6Set_five_spec hci).2 (tab6Set_six_spec hcj).2
      | exact not_shapeC_shapeB (tab6Set_five_spec hcj).2 (tab6Set_six_spec hci).2

theorem tableVI_of_reps {G : Type} [Group G] [Finite G] {a z b z₁ y : G}
    (ha : a ∈ Subgroup.center G)
    (hord : orderOf a = 2 ∧ orderOf z = 2 ∧ orderOf b = 2 ∧ orderOf z₁ = 2)
    (hy : IsConj (a * z) y)
    (hnc : ∀ i j : Fin 5, i ≠ j →
      ¬ IsConj (![a, z, a * z, b, z₁] i) (![a, z, a * z, b, z₁] j))
    (hK : Nat.card ↥(Gx y) = 30720) (hB : (tab6Base a z y).ncard = 5774)
    (c : Fin 8 → G) (hc : ∀ i, c i ∈ tab6Set a z b z₁ y i)
    (hstab : ∀ i, Nat.card ↥(Gx y ⊓ Gx (c i)) = ![384, 1024, 48, 64, 32, 240, 20, 16] i)
    (h3A : IsShapeD8TimesS3 ↥(Gx y ⊓ Gx (c 2)))
    (h4B : IsShapeTwoTwoTimesD8 ↥(Gx y ⊓ Gx (c 4)))
    (h5E : IsShapeZ2TimesD10 ↥(Gx y ⊓ Gx (c 6)))
    (h6A : IsShapeZ2TimesD8 ↥(Gx y ⊓ Gx (c 7))) : TableVIData a z b z₁ y := by
  have hne_az : a * z ≠ 1 :=
    mul_center_ne_one_of_not_conj hord.2.1
      (fun hconj => (hnc 0 1 (by decide)) (by simpa using hconj))
  have haz2 : orderOf (a * z) = 2 := orderOf_mul_center_two ha hord.1 hord.2.1 hne_az
  have hsum : ∑ i : Fin 8,
      Nat.card ↥(Gx y) / (![384, 1024, 48, 64, 32, 240, 20, 16] : Fin 8 → ℕ) i
      = (tab6Base a z y).ncard := by
    rw [hK, hB]
    decide
  obtain ⟨hpart, hstab'⟩ := orbitPartition_of_rows (Gx y) (tab6Base a z y)
      (tab6Set a z b z₁ y) c ![384, 1024, 48, 64, 32, 240, 20, 16]
      (by intro i x hx; fin_cases i <;> exact hx.1)
      (fun i j hij => tab6Set_disjoint ha hord hnc i j hij)
      (by
        intro i k hk x hx
        have hky : k * y * k⁻¹ = y := by rw [← mem_Gx.mp hk]; group
        have := (mem_tab6Set_conj ha z b z₁ y x k i).mpr hx
        rwa [hky] at this)
      hc hstab hsum
  refine ⟨hpart, hstab', ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    exact nonempty_mulEquiv_of_mem_conjOrbit (hS := hpart.orbit 2) (hc₀ := hc 2) hc' h3A
  · intro c' hc'
    exact nonempty_mulEquiv_of_mem_conjOrbit (hS := hpart.orbit 4) (hc₀ := hc 4) hc' h4B
  · intro c' hc'
    have hfive := tab6Set_five_spec hc'
    have hbase := tab6Set_mem_base hc'
    have hc'ord : orderOf c' = 2 := (Section3.orderOf_eq_of_isConj_class hbase.1).symm.trans haz2
    have hc'c' : c' * c' = 1 := by rw [← pow_two, ← hc'ord]; exact pow_orderOf_eq_one c'
    have hyord : orderOf y = 2 := (Section3.orderOf_eq_of_isConj_class hy.symm).trans haz2
    have hyy : y * y = 1 := by rw [← pow_two, ← hyord]; exact pow_orderOf_eq_one y
    have h240 : Nat.card ↥(Gx y ⊓ Gx c') = 240 := by
      have := hstab' 5 c' hc'
      simpa using this
    exact isNonsplitDoubleCoverOfS5_inf_Gx hyy hc'c' hfive.1 hfive.2 h240
  · intro c' hc'
    exact nonempty_mulEquiv_of_mem_conjOrbit (hS := hpart.orbit 6) (hc₀ := hc 6) hc' h5E
  · intro c' hc'
    exact nonempty_mulEquiv_of_mem_conjOrbit (hS := hpart.orbit 7) (hc₀ := hc 7) hc' h6A

end CFSG.EvenSporadicStandard.HNRecog.Section3Model
