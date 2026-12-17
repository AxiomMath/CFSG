module

public import Certificates.Certificate899102
import CFSG.RankThree.PartTwo.Sec4.T444.Item434AltPerm
import CFSG.Shared.Certificates.Certificate899102

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Levi

open CFSG.RankThree.PartTwo.Census.Carrier.Sp6Two CFSG.Quasithin.G2U
open CFSG.RankThree.PartTwo.Sec4.Item434SmallTwoIII CFSG.RankThree.PartTwo.Sec4.Item434Kit

section Cert


private theorem centralizer_one : Subgroup.centralizer ({1} : Set H6) = ⊤ := by
  ext x
  simp [Subgroup.mem_centralizer_iff]

private theorem card_cen_conj_inv (g x : H6) :
    Nat.card (Subgroup.centralizer {g⁻¹ * x * g}) = Nat.card (Subgroup.centralizer {x}) := by
  simpa only [inv_inv] using card_cen_conj g⁻¹ x

theorem exists_single_of_card {y : H6} (hy : y ∈ baseA zH)
    (hc : Nat.card (Subgroup.centralizer {y}) = 2160) :
    ∃ (p : Fin 3) (a : ZMod 3), a ≠ 0 ∧ y = zH p ^ a.val := by
  obtain ⟨p, k, hk, rfl⟩ := Sp6Transv.single_of_card hy hc
  rcases hk with rfl | rfl
  · exact ⟨p, 1, one_ne_zero, by rw [ZMod.val_one]⟩
  · exact ⟨p, 2, by decide, by rw [show (2 : ZMod 3).val = 2 from rfl]⟩

private theorem card_closure_le_nine {p q : Fin 3} {S : Set H6}
    (hS : ∀ x ∈ S, x ∈ Subgroup.zpowers (zH p) ⊔ Subgroup.zpowers (zH q)) :
    Nat.card (Subgroup.closure S) ≤ 9 := by
  have hle : Subgroup.closure S ≤ Subgroup.zpowers (zH p) ⊔ Subgroup.zpowers (zH q) :=
    (Subgroup.closure_le _).mpr hS
  refine (Subgroup.card_le_of_le hle).trans ?_
  by_cases hpq : p = q
  · subst hpq
    rw [sup_idem, Nat.card_zpowers, orderOf_z wreathFacts_zH]
    norm_num
  · exact ((isElemAbelian_sup_zpowers wreathFacts_zH hpq).2).le

private theorem pow_mem_zpowers (p : Fin 3) (n : ℕ) : zH p ^ n ∈ Subgroup.zpowers (zH p) :=
  pow_mem (Subgroup.mem_zpowers _) _

theorem exists_conj_torus {c₁ c₂ c₃ : H6}
    (hBe : CFSG.Assembly.IsElemAbelian 3 (Subgroup.closure ({c₁, c₂, c₃} : Set H6)))
    (hBc : Nat.card (Subgroup.closure ({c₁, c₂, c₃} : Set H6)) = 27)
    (h₁ : Nat.card (Subgroup.centralizer {c₁}) = 2160)
    (h₂ : Nat.card (Subgroup.centralizer {c₂}) = 2160)
    (h₃ : Nat.card (Subgroup.centralizer {c₃}) = 2160) :
    ∃ (g : H6) (p₁ p₂ p₃ : Fin 3) (a₁ a₂ a₃ : ZMod 3), p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      a₃ ≠ 0 ∧ g * zH p₁ ^ a₁.val * g⁻¹ = c₁ ∧ g * zH p₂ ^ a₂.val * g⁻¹ = c₂ ∧
      g * zH p₃ ^ a₃.val * g⁻¹ = c₃ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set B := Subgroup.closure ({c₁, c₂, c₃} : Set H6) with hBdef
  have hBp : IsPGroup 3 B := IsPGroup.of_card (n := 3) (by rw [hBc]; norm_num)
  obtain ⟨g, hg⟩ := CFSG.RankThree.PartTwo.Sec4.Item434AltPerm.exists_le_map_conj_of_card
    (P₀ := wreathW zH CFSG.RankThree.PartTwo.Sec4.Item434SmallTwoIII.tH) (by rw [card_wreathW_zH, factorization_card_H6]; norm_num) hBp
  have hPg : B.map (MulAut.conj g⁻¹).toMonoidHom = baseA zH :=
    eq_baseA_of_le_wreathW wreathFacts_zH card_wreathW_zH
      (CFSG.RankThree.PartTwo.Sec4.Item434AltPerm.map_conj_inv_le hg)
      (CFSG.RankThreeEvenClassification.Helpers.isElemAbelian_map 3 _ B hBe)
      (by rw [Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective, hBc])
  have hcl : Subgroup.closure ({g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g} : Set H6) =
      baseA zH := by
    rw [← hPg, hBdef, MonoidHom.map_closure]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
  have hmem : ∀ x ∈ ({g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g} : Set H6), x ∈ baseA zH :=
    fun x hx => hcl ▸ Subgroup.subset_closure hx
  obtain ⟨p₁, a₁, ha₁, e₁⟩ := exists_single_of_card
    (hmem (g⁻¹ * c₁ * g) (by simp))
    (by rw [card_cen_conj_inv]; exact h₁)
  obtain ⟨p₂, a₂, ha₂, e₂⟩ := exists_single_of_card
    (hmem (g⁻¹ * c₂ * g) (by simp))
    (by rw [card_cen_conj_inv]; exact h₂)
  obtain ⟨p₃, a₃, ha₃, e₃⟩ := exists_single_of_card
    (hmem (g⁻¹ * c₃ * g) (by simp))
    (by rw [card_cen_conj_inv]; exact h₃)
  have hcard : Nat.card (Subgroup.closure
      ({g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g} : Set H6)) = 27 := by
    rw [hcl, card_baseA wreathFacts_zH]
  have hsets : ∀ x ∈ ({g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g} : Set H6),
      x = zH p₁ ^ a₁.val ∨ x = zH p₂ ^ a₂.val ∨ x = zH p₃ ^ a₃.val := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl e₁
    · exact Or.inr (Or.inl e₂)
    · exact Or.inr (Or.inr e₃)
  refine ⟨g, p₁, p₂, p₃, a₁, a₂, a₃, ?_, ?_, ha₁, ha₂, ha₃, ?_, ?_, ?_⟩
  · intro h
    subst h
    have := card_closure_le_nine (p := p₁) (q := p₃)
      (S := {g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g}) (fun x hx => by
        rcases hsets x hx with rfl | rfl | rfl
        · exact Subgroup.mem_sup_left (pow_mem_zpowers _ _)
        · exact Subgroup.mem_sup_left (pow_mem_zpowers _ _)
        · exact Subgroup.mem_sup_right (pow_mem_zpowers _ _))
    omega
  · intro h
    subst h
    have := card_closure_le_nine (p := p₂) (q := p₁)
      (S := {g⁻¹ * c₁ * g, g⁻¹ * c₂ * g, g⁻¹ * c₃ * g}) (fun x hx => by
        rcases hsets x hx with rfl | rfl | rfl
        · exact Subgroup.mem_sup_right (pow_mem_zpowers _ _)
        · exact Subgroup.mem_sup_left (pow_mem_zpowers _ _)
        · exact Subgroup.mem_sup_left (pow_mem_zpowers _ _))
    omega
  · rw [← e₁]; group
  · rw [← e₂]; group
  · rw [← e₃]; group

end Cert

end CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Levi
