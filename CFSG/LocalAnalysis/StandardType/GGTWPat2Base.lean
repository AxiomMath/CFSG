module

public import CFSG.LocalAnalysis.StandardType.GGTwoDepSmallS0
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLDType
public import CFSG.LocalAnalysis.StandardType.GGResLeaf
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix

public section

namespace CFSG.StandardType

open CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private lemma ggTWPat2_ck_zero {Γ : Type*} {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (hC : GGIntCartan M C) {u v : Γ} (huv : u ≠ v) (hM : M u v = 2) : C u v = 0 := by
  rcases hC.2 u v huv with h | h | h | h
  · exact h.2.1
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

lemma ggTWPat2_ck_three {Γ : Type*} {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (hC : GGIntCartan M C) {u v : Γ} (huv : u ≠ v) (hM : M u v = 3) : C u v = -1 := by
  rcases hC.2 u v huv with h | h | h | h
  · exfalso; omega
  · exact h.2.1
  · exfalso; omega
  · exfalso; omega

lemma ggTWPat2_mk_three_of_ck_neg {Γ : Type*} {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (hC : GGIntCartan M C) {u v : Γ} (huv : u ≠ v) (hM : M u v = 2 ∨ M u v = 3)
    (h : C u v = -1) : M u v = 3 := by
  rcases hM with h2 | h3
  · have := ggTWPat2_ck_zero hC huv h2; omega
  · exact h3

@[expose]
noncomputable def ggTWPat2_xiE (N : ℕ) :
    Fin (N - 3) ≃ {c : Fin (N - 1) // ggTWInJ N GGTWPos.ends c.val} where
  toFun k := ⟨⟨k.val + 1, by omega⟩, by
    simp only [ggTWInJ]; exact ⟨by omega, by omega⟩⟩
  invFun j := ⟨j.val.val - 1, by have := j.2; simp only [ggTWInJ] at this; omega⟩
  left_inv k := by apply Fin.ext; simp
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hj : 1 ≤ j.val.val := by
      have := j.2; simp only [ggTWInJ] at this; exact this.1
    simp only
    omega

@[expose]
noncomputable def ggTWPat2_xiA (N : ℕ) :
    Fin (N - 3) ≃ {c : Fin (N - 1) // ggTWInJ N GGTWPos.adj c.val} where
  toFun k := ⟨⟨k.val, by omega⟩, by
    simp only [ggTWInJ]; exact (by omega : k.val + 4 ≤ N)⟩
  invFun j := ⟨j.val.val, by have := j.2; simp only [ggTWInJ] at this; omega⟩
  left_inv k := by apply Fin.ext; rfl
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    simp only

lemma ggTWPat2_two_preimages {Λa β : Type} [Fintype Λa] [DecidableEq Λa] [DecidableEq β]
    (hΛa : Nat.card Λa = 2) (p : Λa → β) (hp_inj : Function.Injective p)
    {u v : β} (_huv : u ≠ v) (hmem : ∀ a, p a = u ∨ p a = v) :
    ∃ a₁ a₂ : Λa, a₁ ≠ a₂ ∧ p a₁ = u ∧ p a₂ = v := by
  have hcard : Fintype.card Λa = 2 := by simpa using hΛa
  have : Nonempty Λa := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Λa)
    (Classical.arbitrary Λa)
  have hab : Classical.arbitrary Λa ≠ b := Ne.symm hb
  rcases hmem (Classical.arbitrary Λa) with ha | ha <;> rcases hmem b with hb' | hb'
  · exact absurd (ha.trans hb'.symm) (fun h => hab (hp_inj h))
  · exact ⟨Classical.arbitrary Λa, b, hab, ha, hb'⟩
  · exact ⟨b, Classical.arbitrary Λa, Ne.symm hab, hb', ha⟩
  · exact absurd (ha.trans hb'.symm) (fun h => hab (hp_inj h))

lemma ggTWPat2_cross {N : ℕ} {Λa : Type} [Fintype Λa] [DecidableEq Λa]
    {Q : Fin (N - 1) → Prop}
    {MK : CoxeterMatrix ({c : Fin (N - 1) // Q c} ⊕ Λa)}
    {CK : Matrix ({c : Fin (N - 1) // Q c} ⊕ Λa) ({c : Fin (N - 1) // Q c} ⊕ Λa) ℤ}
    (hCK : GGIntCartan MK CK)
    (e : Fin (N - 1) ≃ ({c : Fin (N - 1) // Q c} ⊕ Λa))
    (he : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (ξ : Fin (N - 3) ≃ {c : Fin (N - 1) // Q c}) (a : Λa) (k : Fin (N - 3))
    (c : Fin (N - 1)) (hc : c = (ξ k).val)
    (hadj : ∀ m : Fin (N - 3),
      ((e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inl (ξ m))).val ∨
       (e.symm (Sum.inl (ξ m))).val + 1 = (e.symm (Sum.inr a)).val) ↔ m = k) :
    (∀ j : {c : Fin (N - 1) // Q c},
      CK (Sum.inr a) (Sum.inl j) = (if j.1 = c then -1 else 0) ∧
        CK (Sum.inl j) (Sum.inr a) = (if j.1 = c then -1 else 0)) := by
  intro j
  set m : Fin (N - 3) := ξ.symm j with hm
  have hjm : ξ m = j := by rw [hm]; exact Equiv.apply_symm_apply ξ j
  have hgm : e.symm (Sum.inl j) = e.symm (Sum.inl (ξ m)) := by rw [← hjm]
  have hpe : e.symm (Sum.inr a) ≠ e.symm (Sum.inl j) := by
    intro h
    exact Sum.inr_ne_inl (e.symm.injective h)
  have hje : j.1 = c ↔ m = k := by
    constructor
    · intro h
      have h1 : (ξ m).val = (ξ k).val := by
        rw [← hjm] at h
        rw [h, hc]
      exact ξ.injective (Subtype.ext h1)
    · intro h
      rw [← hjm, hc, h]
  have hadj' : ((e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inl j)).val ∨
      (e.symm (Sum.inl j)).val + 1 = (e.symm (Sum.inr a)).val) ↔ m = k := by
    rw [hgm]; exact hadj m
  have hA : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inl j)) =
      (if j.1 = c then 3 else 2) := by
    rw [ggQ2_A_label, ite_eq_right hpe]
    by_cases h : ((e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inl j)).val ∨
        (e.symm (Sum.inl j)).val + 1 = (e.symm (Sum.inr a)).val)
    · rw [ite_eq_left h, ite_eq_left (hje.mpr (hadj'.mp h))]
    · rw [ite_eq_right h, ite_eq_right (fun hjc => h (hadj'.mpr (hje.mp hjc)))]
  have hA' : CoxeterMatrix.A (N - 1) (e.symm (Sum.inl j)) (e.symm (Sum.inr a)) =
      (if j.1 = c then 3 else 2) := by
    rw [ggQ2_A_label, ite_eq_right (Ne.symm hpe)]
    by_cases h : ((e.symm (Sum.inl j)).val + 1 = (e.symm (Sum.inr a)).val ∨
        (e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inl j)).val)
    · rw [ite_eq_left h, ite_eq_left (hje.mpr (hadj'.mp (Or.symm h)))]
    · rw [ite_eq_right h, ite_eq_right (fun hjc => h (Or.symm (hadj'.mpr (hje.mp hjc))))]
  have hMK : MK (Sum.inr a) (Sum.inl j) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inl j)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  have hMK' : MK (Sum.inl j) (Sum.inr a) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inl j)) (e.symm (Sum.inr a)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  have hne : (Sum.inr a : {c : Fin (N - 1) // Q c} ⊕ Λa) ≠ Sum.inl j := Sum.inr_ne_inl
  have hne' : (Sum.inl j : {c : Fin (N - 1) // Q c} ⊕ Λa) ≠ Sum.inr a := Sum.inl_ne_inr
  constructor
  · by_cases hjc : j.1 = c
    · rw [ite_eq_left hjc]
      exact ggTWPat2_ck_three hCK hne (by
        have h3 : MK (Sum.inr a) (Sum.inl j) = 3 := by rw [hMK, hA, ite_eq_left hjc]
        exact h3)
    · rw [ite_eq_right hjc]
      exact ggTWPat2_ck_zero hCK hne (by
        have h2 : MK (Sum.inr a) (Sum.inl j) = 2 := by rw [hMK, hA, ite_eq_right hjc]
        exact h2)
  · by_cases hjc : j.1 = c
    · rw [ite_eq_left hjc]
      exact ggTWPat2_ck_three hCK hne' (by
        have h3 : MK (Sum.inl j) (Sum.inr a) = 3 := by rw [hMK', hA', ite_eq_left hjc]
        exact h3)
    · rw [ite_eq_right hjc]
      exact ggTWPat2_ck_zero hCK hne' (by
        have h2 : MK (Sum.inl j) (Sum.inr a) = 2 := by rw [hMK', hA', ite_eq_right hjc]
        exact h2)

lemma ggTWPat2_cross_zero {N : ℕ} {Λa : Type} [Fintype Λa] [DecidableEq Λa]
    {Q : Fin (N - 1) → Prop}
    {MK : CoxeterMatrix ({c : Fin (N - 1) // Q c} ⊕ Λa)}
    {CK : Matrix ({c : Fin (N - 1) // Q c} ⊕ Λa) ({c : Fin (N - 1) // Q c} ⊕ Λa) ℤ}
    (hCK : GGIntCartan MK CK)
    (e : Fin (N - 1) ≃ ({c : Fin (N - 1) // Q c} ⊕ Λa))
    (he : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (ξ : Fin (N - 3) ≃ {c : Fin (N - 1) // Q c}) (a : Λa)
    (hno : ∀ m : Fin (N - 3),
      ¬ ((e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inl (ξ m))).val ∨
         (e.symm (Sum.inl (ξ m))).val + 1 = (e.symm (Sum.inr a)).val)) :
    (∀ j : {c : Fin (N - 1) // Q c},
      CK (Sum.inr a) (Sum.inl j) = 0 ∧ CK (Sum.inl j) (Sum.inr a) = 0) := by
  intro j
  set m : Fin (N - 3) := ξ.symm j with hm
  have hjm : ξ m = j := by rw [hm]; exact Equiv.apply_symm_apply ξ j
  have hgm : e.symm (Sum.inl j) = e.symm (Sum.inl (ξ m)) := by rw [← hjm]
  have hpe : e.symm (Sum.inr a) ≠ e.symm (Sum.inl j) := by
    intro h
    exact Sum.inr_ne_inl (e.symm.injective h)
  have hA : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inl j)) = 2 := by
    rw [ggQ2_A_label, ite_eq_right hpe, ite_eq_right]
    intro h
    exact hno m (by simpa [hgm] using h)
  have hA' : CoxeterMatrix.A (N - 1) (e.symm (Sum.inl j)) (e.symm (Sum.inr a)) = 2 := by
    rw [ggQ2_A_label, ite_eq_right (Ne.symm hpe), ite_eq_right]
    intro h
    exact hno m (by simpa [hgm] using Or.symm h)
  have hMK : MK (Sum.inr a) (Sum.inl j) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inl j)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  have hMK' : MK (Sum.inl j) (Sum.inr a) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inl j)) (e.symm (Sum.inr a)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  exact ⟨ggTWPat2_ck_zero hCK Sum.inr_ne_inl (by rw [hMK]; exact hA),
    ggTWPat2_ck_zero hCK Sum.inl_ne_inr (by rw [hMK']; exact hA')⟩

lemma ggTWPat2_inr_adj {N : ℕ} {Λa : Type} [Fintype Λa] [DecidableEq Λa]
    {Q : Fin (N - 1) → Prop}
    {MK : CoxeterMatrix ({c : Fin (N - 1) // Q c} ⊕ Λa)}
    {CK : Matrix ({c : Fin (N - 1) // Q c} ⊕ Λa) ({c : Fin (N - 1) // Q c} ⊕ Λa) ℤ}
    (hCK : GGIntCartan MK CK)
    (e : Fin (N - 1) ≃ ({c : Fin (N - 1) // Q c} ⊕ Λa))
    (he : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (a b : Λa) (hne : a ≠ b)
    (hadj : (e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inr b)).val ∨
      (e.symm (Sum.inr b)).val + 1 = (e.symm (Sum.inr a)).val) :
    CK (Sum.inr a) (Sum.inr b) = -1 ∧ CK (Sum.inr b) (Sum.inr a) = -1 := by
  have hpe : e.symm (Sum.inr a) ≠ e.symm (Sum.inr b) := by
    intro h; exact hne (Sum.inr.inj (e.symm.injective h))
  have hA : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) = 3 := by
    rw [ggQ2_A_label, ite_eq_right hpe, ite_eq_left hadj]
  have hA' : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr b)) (e.symm (Sum.inr a)) = 3 := by
    rw [ggQ2_A_label, ite_eq_right (Ne.symm hpe), ite_eq_left (Or.symm hadj)]
  have hMK : MK (Sum.inr a) (Sum.inr b) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  have hMK' : MK (Sum.inr b) (Sum.inr a) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr b)) (e.symm (Sum.inr a)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  exact ⟨ggTWPat2_ck_three hCK (fun h => hne (Sum.inr.inj h)) (by rw [hMK]; exact hA),
    ggTWPat2_ck_three hCK (fun h => hne (Sum.inr.inj h).symm) (by rw [hMK']; exact hA')⟩

lemma ggTWPat2_inr_nonadj {N : ℕ} {Λa : Type} [Fintype Λa] [DecidableEq Λa]
    {Q : Fin (N - 1) → Prop}
    {MK : CoxeterMatrix ({c : Fin (N - 1) // Q c} ⊕ Λa)}
    {CK : Matrix ({c : Fin (N - 1) // Q c} ⊕ Λa) ({c : Fin (N - 1) // Q c} ⊕ Λa) ℤ}
    (hCK : GGIntCartan MK CK)
    (e : Fin (N - 1) ≃ ({c : Fin (N - 1) // Q c} ⊕ Λa))
    (he : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (a b : Λa) (hne : a ≠ b)
    (hnadj : ¬ ((e.symm (Sum.inr a)).val + 1 = (e.symm (Sum.inr b)).val ∨
      (e.symm (Sum.inr b)).val + 1 = (e.symm (Sum.inr a)).val)) :
    CK (Sum.inr a) (Sum.inr b) = 0 ∧ CK (Sum.inr b) (Sum.inr a) = 0 := by
  have hpe : e.symm (Sum.inr a) ≠ e.symm (Sum.inr b) := by
    intro h; exact hne (Sum.inr.inj (e.symm.injective h))
  have hA : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) = 2 := by
    rw [ggQ2_A_label, ite_eq_right hpe, ite_eq_right hnadj]
  have hA' : CoxeterMatrix.A (N - 1) (e.symm (Sum.inr b)) (e.symm (Sum.inr a)) = 2 := by
    rw [ggQ2_A_label, ite_eq_right (Ne.symm hpe), ite_eq_right (fun h => hnadj (Or.symm h))]
  have hMK : MK (Sum.inr a) (Sum.inr b) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  have hMK' : MK (Sum.inr b) (Sum.inr a) =
      CoxeterMatrix.A (N - 1) (e.symm (Sum.inr b)) (e.symm (Sum.inr a)) := by
    rw [he, CoxeterMatrix.reindex_apply]
  exact ⟨ggTWPat2_ck_zero hCK (fun h => hne (Sum.inr.inj h)) (by rw [hMK]; exact hA),
    ggTWPat2_ck_zero hCK (fun h => hne (Sum.inr.inj h).symm) (by rw [hMK']; exact hA')⟩

lemma ggTWPat2_path {N : ℕ} {Λa : Type} [Fintype Λa] [DecidableEq Λa]
    {Q : Fin (N - 1) → Prop}
    {MK : CoxeterMatrix ({c : Fin (N - 1) // Q c} ⊕ Λa)}
    {CK : Matrix ({c : Fin (N - 1) // Q c} ⊕ Λa) ({c : Fin (N - 1) // Q c} ⊕ Λa) ℤ}
    (hCK : GGIntCartan MK CK)
    (e : Fin (N - 1) ≃ ({c : Fin (N - 1) // Q c} ⊕ Λa))
    (he : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (hJ : ∀ i j : {c : Fin (N - 1) // Q c},
      CK (Sum.inl i) (Sum.inl j) = CartanMatrix.A (N - 1) i.1 j.1)
    (ξ : Fin (N - 3) ≃ {c : Fin (N - 1) // Q c}) (d : ℕ)
    (hξ : ∀ k : Fin (N - 3), ((ξ k).val).val = k.val + d)
    (g : Fin (N - 3) → Fin (N - 1))
    (hg : ∀ k : Fin (N - 3), g k = e.symm (Sum.inl (ξ k))) :
    ∀ i j : Fin (N - 3), i ≠ j →
      ((g i).val + 1 = (g j).val ∨ (g j).val + 1 = (g i).val ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  intro i j hij
  have hξij : ξ i ≠ ξ j := fun h => hij (ξ.injective h)
  have hgi : g i ≠ g j := by
    intro h
    rw [hg i, hg j] at h
    exact hξij (Sum.inl.inj (e.symm.injective h))
  have hne : (Sum.inl (ξ i) : {c : Fin (N - 1) // Q c} ⊕ Λa) ≠ Sum.inl (ξ j) :=
    fun h => hξij (Sum.inl.inj h)
  have hMKval : MK (Sum.inl (ξ i)) (Sum.inl (ξ j)) =
      CoxeterMatrix.A (N - 1) (g i) (g j) := by
    rw [he, CoxeterMatrix.reindex_apply, hg i, hg j]
  have hA3 : CoxeterMatrix.A (N - 1) (g i) (g j) = 3 ↔
      CartanMatrix.A (N - 1) (ξ i).val (ξ j).val = -1 := by
    constructor
    · intro h3
      have hMK : MK (Sum.inl (ξ i)) (Sum.inl (ξ j)) = 3 := by rw [hMKval]; exact h3
      have hC := ggTWPat2_ck_three hCK hne hMK
      rw [hJ (ξ i) (ξ j)] at hC
      exact hC
    · intro hCA
      have hC : CK (Sum.inl (ξ i)) (Sum.inl (ξ j)) = -1 := by
        rw [hJ (ξ i) (ξ j)]; exact hCA
      have h23 : MK (Sum.inl (ξ i)) (Sum.inl (ξ j)) = 2 ∨
          MK (Sum.inl (ξ i)) (Sum.inl (ξ j)) = 3 := by
        rw [hMKval, ggQ2_A_label, ite_eq_right hgi]
        by_cases h : ((g i).val + 1 = (g j).val ∨ (g j).val + 1 = (g i).val)
        · right; rw [ite_eq_left h]
        · left; rw [ite_eq_right h]
      have hMK3 := ggTWPat2_mk_three_of_ck_neg hCK hne h23 hC
      rw [hMKval] at hMK3
      exact hMK3
  have hA3iff : ((g i).val + 1 = (g j).val ∨ (g j).val + 1 = (g i).val) ↔
      CoxeterMatrix.A (N - 1) (g i) (g j) = 3 := by
    rw [ggQ2_A_label, ite_eq_right hgi]
    by_cases h : ((g i).val + 1 = (g j).val ∨ (g j).val + 1 = (g i).val)
    · rw [ite_eq_left h]; exact iff_of_true h rfl
    · rw [ite_eq_right h]; exact iff_of_false h (by norm_num)
  have hCA3iff : CartanMatrix.A (N - 1) (ξ i).val (ξ j).val = -1 ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    have hξne : (ξ i).val ≠ (ξ j).val := fun h => hξij (Subtype.ext h)
    rw [pks_cartanA_entry, ite_eq_right hξne]
    have hcond : (((ξ i).val).val + 1 = ((ξ j).val).val ∨
        ((ξ j).val).val + 1 = ((ξ i).val).val) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
      have hi := hξ i
      have hj := hξ j
      omega
    by_cases h : (((ξ i).val).val + 1 = ((ξ j).val).val ∨
        ((ξ j).val).val + 1 = ((ξ i).val).val)
    · rw [ite_eq_left h]; exact iff_of_true rfl (hcond.mp h)
    · rw [ite_eq_right h]; exact iff_of_false (by norm_num) (fun hh => h (hcond.mpr hh))
  exact hA3iff.trans (hA3.trans hCA3iff)

end CFSG.StandardType
