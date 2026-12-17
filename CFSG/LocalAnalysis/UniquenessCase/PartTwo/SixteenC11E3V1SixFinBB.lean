module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

variable {G : Type*} [Group G]

private lemma s1611e3_ncard_eight {a b c : G} (ha : a * a = 1) (hb : b * b = 1)
    (_hc : c * c = 1) (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) (hcP : c ∉ ({1, a, b, a * b} : Set G)) :
    ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G).ncard = 8 := by
  have hcfour := sixFin_closure_four ha hb hab ha1 hb1 hne
  have hPsub : (Subgroup.closure {a, b} : Set G) = ({1, a, b, a * b} : Set G) := by
    apply Set.Subset.antisymm
    · intro z hz
      have h := hcfour.2 z hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz | hz
      · rw [hz]; exact (Subgroup.closure {a, b}).one_mem
      · rw [hz]; exact Subgroup.subset_closure (by simp)
      · rw [hz]; exact Subgroup.subset_closure (by simp)
      · rw [hz]
        exact (Subgroup.closure {a, b}).mul_mem (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
  have hcP' : c ∉ (Subgroup.closure {a, b} : Set G) := by rwa [hPsub]
  have hPcard : ({1, a, b, a * b} : Set G).ncard = 4 := by
    rw [Set.ncard_eq_four]
    refine ⟨1, a, b, a * b, ha1.symm, hb1.symm, ?_, hne, ?_, ?_, rfl⟩
    · intro h
      have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
      have : a = b := by
        calc a = a * b * b⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
          _ = 1 * b⁻¹ := by rw [h.symm]
          _ = b := by rw [hb_inv, one_mul]
      exact hne this
    · intro h
      have : b = 1 := by
        have h3 := congrArg (fun z => a * z) h
        rw [ha, ← mul_assoc, ha, one_mul] at h3
        exact h3.symm
      exact hb1 this
    · intro h
      have : a = 1 := by
        have h3 := congrArg (fun z => z * b⁻¹) h
        rw [mul_assoc, mul_inv_cancel, mul_one] at h3
        exact h3.symm
      exact ha1 this
  have hQcard : ((fun w => c * w) '' ({1, a, b, a * b} : Set G)).ncard = 4 := by
    rw [Set.ncard_image_of_injective _ (fun u v huv => mul_left_cancel huv), hPcard]
  have hdisj : Disjoint ({1, a, b, a * b} : Set G)
      ((fun w => c * w) '' ({1, a, b, a * b} : Set G)) := by
    rw [Set.disjoint_left]
    intro z hzP hzQ
    obtain ⟨w, hwP, rfl⟩ := hzQ
    have hzP' : c * w ∈ (Subgroup.closure {a, b} : Set G) := by rwa [hPsub]
    have hwP' : w ∈ (Subgroup.closure {a, b} : Set G) := by rwa [hPsub]
    have _hc : c ∈ (Subgroup.closure {a, b} : Set G) := by
      have hcw : c = (c * w) * w⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      rw [hcw]
      exact (Subgroup.closure {a, b}).mul_mem hzP'
        ((Subgroup.closure {a, b}).inv_mem hwP')
    exact hcP' _hc
  have hS : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G) =
      ({1, a, b, a * b} : Set G) ∪ ((fun w => c * w) '' ({1, a, b, a * b} : Set G)) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image]
    constructor
    · rintro (hz | hz | hz | hz | hz | hz | hz | hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr (Or.inl hz))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hz)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hz)))
      · exact Or.inr ⟨1, Or.inl rfl, by rw [hz, mul_one]⟩
      · exact Or.inr ⟨a, Or.inr (Or.inl rfl), by rw [hz, hac.symm]⟩
      · exact Or.inr ⟨b, Or.inr (Or.inr (Or.inl rfl)), by rw [hz, hbc.symm]⟩
      · exact Or.inr ⟨a * b, Or.inr (Or.inr (Or.inr rfl)),
          by rw [hz, ← mul_assoc, ← hac, mul_assoc, ← hbc, ← mul_assoc]⟩
    · rintro (hz | ⟨w, hw, hwz⟩)
      · rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
      · rcases hw with hw | hw | hw | hw
        · rw [hw] at hwz
          rw [← hwz, mul_one]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [hw] at hwz
          rw [← hwz, hac.symm]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [hw] at hwz
          rw [← hwz, hbc.symm]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · rw [hw] at hwz
          rw [← hwz, ← mul_assoc, ← hac, mul_assoc, ← hbc, ← mul_assoc]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  rw [hS, Set.ncard_union_eq hdisj, hPcard, hQcard]

theorem sixFin_card_two {E : Subgroup G} (_hsq : ∀ x ∈ E, x * x = 1)
    (_hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcard : Nat.card ↥E = 2) :
    ∃ a ∈ E, a ≠ 1 ∧ ∀ x ∈ E, x = 1 ∨ x = a := by
  have hEfin : (E : Set G).Finite := by
    change Finite ↥(E : Set G)
    rw [SetLike.coe_sort_coe]
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hEncard : (E : Set G).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; exact hcard
  obtain ⟨a, haE, ha_notin⟩ : ∃ a ∈ E, a ∉ ({1} : Set G) :=
    exists_mem_not_mem_of_ncard_lt (Set.finite_singleton 1)
      (by rw [Set.ncard_singleton, hcard]; omega)
  have ha1 : a ≠ 1 := by simpa using ha_notin
  refine ⟨a, haE, ha1, ?_⟩
  intro x hxE
  have hsub : ({1, a} : Set G) ⊆ (E : Set G) := by
    intro y hy
    rcases hy with hy | hy
    · rw [hy]; exact E.one_mem
    · rw [hy]; exact haE
  have hpair : ({1, a} : Set G).ncard = 2 := Set.ncard_pair ha1.symm
  have heq : ({1, a} : Set G) = (E : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hEfin
    rw [hEncard, hpair]
  have : x ∈ ({1, a} : Set G) := heq ▸ hxE
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem sixFin_card_four {E : Subgroup G} (hsq : ∀ x ∈ E, x * x = 1)
    (_hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcard : Nat.card ↥E = 4) :
    ∃ a ∈ E, ∃ b ∈ E, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ ∀ x ∈ E, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have hEfin : (E : Set G).Finite := by
    change Finite ↥(E : Set G)
    rw [SetLike.coe_sort_coe]
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hEncard : (E : Set G).ncard = 4 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; exact hcard
  obtain ⟨a, haE, ha_notin⟩ : ∃ a ∈ E, a ∉ ({1} : Set G) :=
    exists_mem_not_mem_of_ncard_lt (Set.finite_singleton 1)
      (by rw [Set.ncard_singleton, hcard]; omega)
  have ha1 : a ≠ 1 := by simpa using ha_notin
  have hfin2 : ({1, a} : Set G).Finite := (Set.finite_singleton a).insert 1
  have h2le : ({1, a} : Set G).ncard ≤ 2 := by
    have := Set.ncard_insert_le (1 : G) ({a} : Set G)
    simpa using this
  obtain ⟨b, hbE, hb_notin⟩ : ∃ b ∈ E, b ∉ ({1, a} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin2 (by omega)
  have hb1 : b ≠ 1 := by intro h; exact hb_notin (by simp [h])
  have hba : b ≠ a := by intro h; exact hb_notin (by simp [h])
  refine ⟨a, haE, b, hbE, ha1, hb1, hba.symm, ?_⟩
  have h4 : ({1, a, b, a * b} : Set G).ncard = 4 := by
    rw [Set.ncard_eq_four]
    refine ⟨1, a, b, a * b, ha1.symm, hb1.symm, ?_, hba.symm, ?_, ?_, rfl⟩
    · intro h
      have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (hsq b hbE)
      have : a = b := by
        calc a = a * b * b⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
          _ = 1 * b⁻¹ := by rw [h.symm]
          _ = b := by rw [hb_inv, one_mul]
      exact hba this.symm
    · intro h
      have : b = 1 := by
        have h3 := congrArg (fun z => a * z) h
        rw [hsq a haE, ← mul_assoc, hsq a haE, one_mul] at h3
        exact h3.symm
      exact hb1 this
    · intro h
      have : a = 1 := by
        have h3 := congrArg (fun z => z * b⁻¹) h
        rw [mul_assoc, mul_inv_cancel, mul_one] at h3
        exact h3.symm
      exact ha1 this
  have hsub : ({1, a, b, a * b} : Set G) ⊆ (E : Set G) := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy | hy | hy
    · rw [hy]; exact E.one_mem
    · rw [hy]; exact haE
    · rw [hy]; exact hbE
    · rw [hy]; exact E.mul_mem haE hbE
  have heq : ({1, a, b, a * b} : Set G) = (E : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hEfin
    rw [hEncard, h4]
  intro x hxE
  have : x ∈ ({1, a, b, a * b} : Set G) := heq ▸ hxE
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem sixFin_card_eight {E : Subgroup G} (hsq : ∀ x ∈ E, x * x = 1)
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcard : Nat.card ↥E = 8) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a * b ∧
      ∀ x ∈ E, x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = c ∨ x = a * c ∨ x = b * c ∨
        x = a * b * c := by
  have hEfin : (E : Set G).Finite := by
    change Finite ↥(E : Set G)
    rw [SetLike.coe_sort_coe]
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hEncard : (E : Set G).ncard = 8 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; exact hcard
  obtain ⟨a, haE, ha_notin⟩ : ∃ a ∈ E, a ∉ ({1} : Set G) :=
    exists_mem_not_mem_of_ncard_lt (Set.finite_singleton 1)
      (by rw [Set.ncard_singleton, hcard]; omega)
  have ha1 : a ≠ 1 := by simpa using ha_notin
  have hfin2 : ({1, a} : Set G).Finite := (Set.finite_singleton a).insert 1
  have h2le : ({1, a} : Set G).ncard ≤ 2 := by
    have := Set.ncard_insert_le (1 : G) ({a} : Set G)
    simpa using this
  obtain ⟨b, hbE, hb_notin⟩ : ∃ b ∈ E, b ∉ ({1, a} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin2 (by omega)
  have hb1 : b ≠ 1 := by intro h; exact hb_notin (by simp [h])
  have hba : b ≠ a := by intro h; exact hb_notin (by simp [h])
  have hfin4 : ({1, a, b, a * b} : Set G).Finite :=
    (((Set.finite_singleton (a * b)).insert b).insert a).insert 1
  have h4le : ({1, a, b, a * b} : Set G).ncard ≤ 4 := by
    have e1 := Set.ncard_insert_le (b : G) ({a * b} : Set G)
    have e2 := Set.ncard_insert_le (a : G) ({b, a * b} : Set G)
    have e3 := Set.ncard_insert_le (1 : G) ({a, b, a * b} : Set G)
    simp only [Set.ncard_singleton] at e1
    omega
  obtain ⟨c, hcE, hc_notin⟩ : ∃ c ∈ E, c ∉ ({1, a, b, a * b} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin4 (by omega)
  have hc1 : c ≠ 1 := by intro h; exact hc_notin (by simp [h])
  have hca : c ≠ a := by intro h; exact hc_notin (by simp [h])
  have hcb : c ≠ b := by intro h; exact hc_notin (by simp [h])
  have hcab : c ≠ a * b := by intro h; exact hc_notin (by simp [h])
  refine ⟨a, haE, b, hbE, c, hcE, ha1, hb1, hc1, hba.symm, hca, hcb, hcab, ?_⟩
  have h8 : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G).ncard = 8 :=
    s1611e3_ncard_eight (hsq a haE) (hsq b hbE) (hsq c hcE) (hcomm a haE b hbE)
      (hcomm a haE c hcE) (hcomm b hbE c hcE) ha1 hb1 hba.symm hc_notin
  have hsub : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G) ⊆ (E : Set G) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz | hz | hz | hz | hz
    · rw [hz]; exact E.one_mem
    · rw [hz]; exact haE
    · rw [hz]; exact hbE
    · rw [hz]; exact E.mul_mem haE hbE
    · rw [hz]; exact hcE
    · rw [hz]; exact E.mul_mem haE hcE
    · rw [hz]; exact E.mul_mem hbE hcE
    · rw [hz]; exact E.mul_mem (E.mul_mem haE hbE) hcE
  have heq : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G) = (E : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hEfin
    rw [hEncard, h8]
  intro x hxE
  have : x ∈ ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G) := heq ▸ hxE
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem sixFin_card_gt {E : Subgroup G} (_hsq : ∀ x ∈ E, x * x = 1)
    (_hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcard : 8 < Nat.card ↥E) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ a ≠ b ∧ c ≠ a ∧
      c ≠ b ∧ c ≠ a * b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ a * b ∧ d ≠ a * c ∧ d ≠ b * c ∧
      d ≠ a * b * c := by
  obtain ⟨a, haE, ha_notin⟩ : ∃ a ∈ E, a ∉ ({1} : Set G) :=
    exists_mem_not_mem_of_ncard_lt (Set.finite_singleton 1)
      (by rw [Set.ncard_singleton]; omega)
  have ha1 : a ≠ 1 := by simpa using ha_notin
  have hfin2 : ({1, a} : Set G).Finite := (Set.finite_singleton a).insert 1
  have h2le : ({1, a} : Set G).ncard ≤ 2 := by
    have := Set.ncard_insert_le (1 : G) ({a} : Set G)
    simpa using this
  obtain ⟨b, hbE, hb_notin⟩ : ∃ b ∈ E, b ∉ ({1, a} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin2 (by omega)
  have hb1 : b ≠ 1 := by intro h; exact hb_notin (by simp [h])
  have hba : b ≠ a := by intro h; exact hb_notin (by simp [h])
  have hfin4 : ({1, a, b, a * b} : Set G).Finite :=
    (((Set.finite_singleton (a * b)).insert b).insert a).insert 1
  have h4le : ({1, a, b, a * b} : Set G).ncard ≤ 4 := by
    have e1 := Set.ncard_insert_le (b : G) ({a * b} : Set G)
    have e2 := Set.ncard_insert_le (a : G) ({b, a * b} : Set G)
    have e3 := Set.ncard_insert_le (1 : G) ({a, b, a * b} : Set G)
    simp only [Set.ncard_singleton] at e1
    omega
  obtain ⟨c, hcE, hc_notin⟩ : ∃ c ∈ E, c ∉ ({1, a, b, a * b} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin4 (by omega)
  have hc1 : c ≠ 1 := by intro h; exact hc_notin (by simp [h])
  have hca : c ≠ a := by intro h; exact hc_notin (by simp [h])
  have hcb : c ≠ b := by intro h; exact hc_notin (by simp [h])
  have hcab : c ≠ a * b := by intro h; exact hc_notin (by simp [h])
  have hfin8 : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G).Finite :=
    (((((((Set.finite_singleton (a * b * c)).insert (b * c)).insert (a * c)).insert c).insert
      (a * b)).insert b).insert a).insert 1
  have h8le : ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G).ncard ≤ 8 := by
    have e1 := Set.ncard_insert_le (b * c : G) ({a * b * c} : Set G)
    have e2 := Set.ncard_insert_le (a * c : G) ({b * c, a * b * c} : Set G)
    have e3 := Set.ncard_insert_le (c : G) ({a * c, b * c, a * b * c} : Set G)
    have e4 := Set.ncard_insert_le (a * b : G) ({c, a * c, b * c, a * b * c} : Set G)
    have e5 := Set.ncard_insert_le (b : G) ({a * b, c, a * c, b * c, a * b * c} : Set G)
    have e6 := Set.ncard_insert_le (a : G) ({b, a * b, c, a * c, b * c, a * b * c} : Set G)
    have e7 := Set.ncard_insert_le (1 : G) ({a, b, a * b, c, a * c, b * c, a * b * c} : Set G)
    simp only [Set.ncard_singleton] at e1
    omega
  obtain ⟨d, hdE, hd_notin⟩ : ∃ d ∈ E,
      d ∉ ({1, a, b, a * b, c, a * c, b * c, a * b * c} : Set G) :=
    exists_mem_not_mem_of_ncard_lt hfin8 (by omega)
  have hd1 : d ≠ 1 := by intro h; exact hd_notin (by simp [h])
  have hda : d ≠ a := by intro h; exact hd_notin (by simp [h])
  have hdb : d ≠ b := by intro h; exact hd_notin (by simp [h])
  have hdc : d ≠ c := by intro h; exact hd_notin (by simp [h])
  have hdab : d ≠ a * b := by intro h; exact hd_notin (by simp [h])
  have hdac : d ≠ a * c := by intro h; exact hd_notin (by simp [h])
  have hdbc : d ≠ b * c := by intro h; exact hd_notin (by simp [h])
  have hdabc : d ≠ a * b * c := by intro h; exact hd_notin (by simp [h])
  exact ⟨a, haE, b, hbE, c, hcE, d, hdE, ha1, hb1, hc1, hd1, hba.symm, hca, hcb, hcab,
    hda, hdb, hdc, hdab, hdac, hdbc, hdabc⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
