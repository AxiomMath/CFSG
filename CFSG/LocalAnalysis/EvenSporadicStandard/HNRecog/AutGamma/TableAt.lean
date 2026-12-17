module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Local
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Five.GammaCount

public section

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma

open CFSG.EvenSporadicStandard.HNRecog CFSG.EvenSporadicStandard.HNRecog.Section3

variable {G : Type} [Group G] {a z : G}

theorem tableVII_partition_at (hL : F5Local G a z) {b : G} (hb : IsConj a b) :
    IsOrbitPartition (Gx b) (oddSet a b) ![orb3A a b, orb5A a b, orb5E a b] := by
  have h := (hL.tableVII b z hb (IsConj.refl z)).partition
  rw [oddSet_rep hb b, orb3A_rep hb b, orb5A_rep hb b, orb5E_rep hb b] at h
  exact h

theorem card_Gxy_orb5E_at (hL : F5Local G a z) {b : G} (hb : IsConj a b) {y : G}
    (hy : y ∈ orb5E a b) : Nat.card ↥(Gxy b y) = 500 := by
  have hy' : y ∈ orb5E b b := by
    rwa [← orb5E_rep hb b] at hy
  exact card_eq_of_isShapeFiveCubeByTwoTwo ((hL.five b z hb (IsConj.refl z)).five_E y hy')

theorem card_of_isNonsplitDoubleCoverOfS5 {Y : Type} [Group Y] [Finite Y]
    (h : IsNonsplitDoubleCoverOfS5 Y) : Nat.card Y = 240 := by
  obtain ⟨Z, _, hZcard, ⟨e⟩, -⟩ := h
  have hq : Nat.card (Y ⧸ Z) = 120 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    norm_num
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z, hZcard, hq]

theorem mem_orb5A_of_exists_order_three (hL : F5Local G a z) {b y : G} (hb : IsConj a b)
    (hy : y ∈ oddSet a b) (h5 : orderOf (b * y) = 5) (hs : ∃ s ∈ Gxy b y, orderOf s = 3) :
    y ∈ orb5A a b := by
  obtain ⟨i, hi⟩ := (tableVII_partition_at hL hb).cover y hy
  fin_cases i
  · exfalso
    simp only [orb3A] at hi
    exact absurd hi.2.1 (by rw [h5]; norm_num)
  · exact hi
  · exfalso
    obtain ⟨s, hsG, hs3⟩ := hs
    have hcard := card_Gxy_orb5E_at hL hb hi
    have hdvd := Subgroup.orderOf_dvd_natCard (Gxy b y) hsG
    rw [hcard, hs3] at hdvd
    norm_num at hdvd

theorem mem_orb5E_of_card_lt (hL : F5Local G a z) [Finite G] {b y : G} (hb : IsConj a b)
    (hy : y ∈ oddSet a b) (h5 : orderOf (b * y) = 5) {t : G} (ht : IsConj a t)
    (htm : t ∈ Gxy b y) (hlt : Nat.card ↥(Gxyz b t y) < 240) : y ∈ orb5E a b := by
  obtain ⟨i, hi⟩ := (tableVII_partition_at hL hb).cover y hy
  fin_cases i
  · exfalso
    simp only [orb3A] at hi
    exact absurd hi.2.1 (by rw [h5]; norm_num)
  · exfalso
    simp only [orb5A] at hi
    have hshape : IsNonsplitDoubleCoverOfS5 ↥(Gxyz b t y) := hi.2.2 t ht htm
    have hcard : Nat.card ↥(Gxyz b t y) = 240 := card_of_isNonsplitDoubleCoverOfS5 hshape
    omega
  · exact hi

end CFSG.EvenSporadicStandard.HNRecog.AutGamma
