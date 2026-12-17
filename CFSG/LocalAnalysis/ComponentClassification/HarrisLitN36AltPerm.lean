module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitHinAltPerm
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.ComponentClassification.HarrisLit.N36

open Equiv Equiv.Perm Subgroup CFSG.ComponentClassification.GSThmB.Catalog82A10
open CFSG.ComponentClassification.HarrisLit.Hin

variable {α : Type*} {σ : Perm α} (hσ : σ * σ = 1)

include hσ in
theorem fixes_support_of_inf_eq_bot [DecidableEq α] [Fintype α] {L : Subgroup (Perm α)}
    (hLperf : ⁅L, L⁆ = L) (hLC : ∀ g ∈ L, g * σ = σ * g)
    (hLn : ∀ x ∈ pairSub hσ, x ∈ alternatingGroup α → ∀ g ∈ L, x * g * x⁻¹ ∈ L)
    (hLB : ∀ y ∈ L, y ∈ pairSub hσ → y = 1) :
    ∀ g ∈ L, ∀ a ∈ σ.supportFinset, g a = a := by
  classical
  have hpres : ∀ g ∈ L, ∀ x, g x ∈ σ.supportFinset ↔ x ∈ σ.supportFinset := fun g hg x =>
    GSThmB.Catalog82A10.mem_support_iff_of_commute (hLC g hg) x
  by_cases hS : σ.supportFinset.card ≤ 4
  · exact perfect_fix_small L hLperf σ.supportFinset hS hpres
  push Not at hS
  have hcomm : ∀ g ∈ L, ∀ x ∈ pairSub hσ, x ∈ alternatingGroup α → g * x = x * g := by
    intro g hg x hx hxA
    have h1 : g * x * g⁻¹ * x⁻¹ ∈ L := by
      have h2 : g * (x * g⁻¹ * x⁻¹) ∈ L := L.mul_mem hg (hLn x hx hxA g⁻¹ (L.inv_mem hg))
      simpa [mul_assoc] using h2
    have h3 : g * x * g⁻¹ * x⁻¹ ∈ pairSub hσ :=
      (pairSub hσ).mul_mem (conj_mem_pairSub hσ (hLC g hg) hx) ((pairSub hσ).inv_mem hx)
    have h4 := hLB _ h1 h3
    calc g * x = g * x * g⁻¹ * x⁻¹ * (x * g) := by group
      _ = x * g := by rw [h4, one_mul]
  have hsw : ∀ a ∈ σ.supportFinset, ∀ b ∈ σ.supportFinset, b ≠ a → b ≠ σ a → ∀ g ∈ L,
      g a = a ∨ g a = σ a ∨ g a = b ∨ g a = σ b := by
    intro a ha b hb hba hbσa g hg
    have hσa : σ a ≠ a := Perm.mem_supportFinset_iff.mp ha
    have hσb : σ b ≠ b := Perm.mem_supportFinset_iff.mp hb
    set e := swap a (σ a) * swap b (σ b) with he
    have heB : e ∈ pairSub hσ := swap_mul_swap_mem_pairSub hσ hba hbσa
    have heA : e ∈ alternatingGroup α := by
      rw [mem_alternatingGroup, he, Perm.sign_mul, Perm.sign_swap hσa.symm,
        Perm.sign_swap hσb.symm]
      decide
    have hab' : a ≠ b := hba.symm
    have haσb : a ≠ σ b := fun h => hbσa (by rw [h, apply_apply_of_mul_self hσ])
    have hea : e a = σ a := by
      rw [he, Perm.mul_apply, swap_apply_of_ne_of_ne hab' haσb, swap_apply_left]
    have hge := hcomm g hg e heB heA
    have h1 : e (g a) = g (σ a) := by
      rw [← hea]
      change (e * g) a = (g * e) a
      rw [hge]
    refine mem_of_swap_mul_swap_ne fun h => ?_
    rw [h1] at h
    exact hσa (g.injective h)
  have hkey : ∀ a ∈ σ.supportFinset, ∀ g ∈ L, g a = a ∨ g a = σ a := by
    intro a ha g hg
    have hcard1 : σ.supportFinset.card - 4 ≤
        ((((σ.supportFinset.erase a).erase (σ a)).erase a).erase (σ a)).card := by
      have := Finset.pred_card_le_card_erase (s := σ.supportFinset) (a := a)
      have := Finset.pred_card_le_card_erase (s := σ.supportFinset.erase a) (a := σ a)
      have := Finset.pred_card_le_card_erase (s := (σ.supportFinset.erase a).erase (σ a)) (a := a)
      have := Finset.pred_card_le_card_erase
        (s := ((σ.supportFinset.erase a).erase (σ a)).erase a) (a := σ a)
      omega
    obtain ⟨b, hb⟩ : (((((σ.supportFinset.erase a).erase (σ a)).erase a).erase (σ a))).Nonempty :=
      Finset.card_pos.mp (by omega)
    simp only [Finset.mem_erase] at hb
    obtain ⟨-, -, hbσa, hba, hbs⟩ := hb
    have hcard2 : σ.supportFinset.card - 4 ≤
        ((((σ.supportFinset.erase a).erase (σ a)).erase b).erase (σ b)).card := by
      have := Finset.pred_card_le_card_erase (s := σ.supportFinset) (a := a)
      have := Finset.pred_card_le_card_erase (s := σ.supportFinset.erase a) (a := σ a)
      have := Finset.pred_card_le_card_erase (s := (σ.supportFinset.erase a).erase (σ a)) (a := b)
      have := Finset.pred_card_le_card_erase
        (s := ((σ.supportFinset.erase a).erase (σ a)).erase b) (a := σ b)
      omega
    obtain ⟨c, hc⟩ : ((((σ.supportFinset.erase a).erase (σ a)).erase b).erase (σ b)).Nonempty :=
      Finset.card_pos.mp (by omega)
    simp only [Finset.mem_erase] at hc
    obtain ⟨hcσb, hcb, hcσa, hca, hcs⟩ := hc
    have h1 := hsw a ha b hbs hba hbσa g hg
    have h2 := hsw a ha c hcs hca hcσa g hg
    have hσcb : σ c ≠ b := fun h => hcσb (by rw [← h, apply_apply_of_mul_self hσ])
    have hσcσb : σ c ≠ σ b := fun h => hcb (σ.injective h)
    have hσba : σ b ≠ a := fun h => hbσa (by rw [← h, apply_apply_of_mul_self hσ])
    have hσbσa : σ b ≠ σ a := fun h => hba (σ.injective h)
    rcases h1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rcases h2 with h' | h' | h' | h' <;> rw [h] at h'
      · exact hba h'
      · exact hbσa h'
      · exact hcb h'.symm
      · exact hσcb h'.symm
    · exfalso
      rcases h2 with h' | h' | h' | h' <;> rw [h] at h'
      · exact hσba h'
      · exact hσbσa h'
      · exact hcσb h'.symm
      · exact hσcσb h'.symm
  intro g hg a ha
  have hP : ({a, σ a} : Finset α).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (by simp)
  exact perfect_fix_small L hLperf {a, σ a} hP (pair_pres hσ hLC (hkey a ha)) g hg a
    (Finset.mem_insert_self _ _)

include hσ in
theorem le_altOn_of_inf_eq_bot [DecidableEq α] [Fintype α] {L : Subgroup (Perm α)}
    (hLperf : ⁅L, L⁆ = L) (hLC : ∀ g ∈ L, g * σ = σ * g)
    (hLn : ∀ x ∈ pairSub hσ, x ∈ alternatingGroup α → ∀ g ∈ L, x * g * x⁻¹ ∈ L)
    (hLB : ∀ y ∈ L, y ∈ pairSub hσ → y = 1) :
    L ≤ altOn σ.supportFinsetᶜ := by
  have hfix := fixes_support_of_inf_eq_bot hσ hLperf hLC hLn hLB
  intro g hg
  refine mem_altOn.mpr ⟨perfect_le_alternating L hLperf hg, fun x hx => ?_⟩
  rw [Finset.mem_compl]
  intro hxs
  exact (Perm.mem_supportFinset_iff.mp hx) (hfix g hg x hxs)

end CFSG.ComponentClassification.HarrisLit.N36
