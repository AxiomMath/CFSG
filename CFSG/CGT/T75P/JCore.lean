module

public import CFSG.CGT.Timmesfeld75.JLemmaQuot
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.CGT.T75P

open CFSG.Open CFSG.CGT.Timmesfeld75

variable {R : Type} [Group R] [Finite R]

theorem jCore' {n : ℕ} (hInd : SimpleCaseUpTo n) (h215 : Lemma215Stmt) {T : Subgroup R}
    (hT : IsWC T) (hcl : Subgroup.normalClosure (T : Set R) = ⊤)
    (h4 : 4 ≤ Nat.card (T.map (QuotientGroup.mk' (CFSG.pCore 2 R))))
    (hn : Nat.card (R ⧸ CFSG.pCore 2 R) < n) :
    IsSimpleGroup (jQuot R) ∧ ListGroup (jQuot R) ∧ IsWC (T.map (jMap R)) ∧
      4 ≤ Nat.card (T.map (jMap R)) ∧
      (∀ x ∈ T.map (jMap R), x ≠ 1 → ∀ y ∈ T.map (jMap R), y ≠ 1 →
        ∃ g ∈ Subgroup.normalizer ((T.map (jMap R) : Subgroup (jQuot R)) : Set (jQuot R)),
          g * x * g⁻¹ = y) ∧
      T ⊓ (jMap R).ker = T ⊓ CFSG.pCore 2 R := by
  classical
  set O := CFSG.pCore 2 R with hO
  set T₁ : Subgroup (R ⧸ O) := T.map (QuotientGroup.mk' O) with hT₁
  have hT₁wc : IsWC T₁ := isWC_map_pCore hT hcl
  have hcl₁ : Subgroup.normalClosure (T₁ : Set (R ⧸ O)) = ⊤ := by
    rw [hT₁, Subgroup.coe_map, ← Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _),
      hcl, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hO2 : ∀ N : Subgroup (R ⧸ O), N.Normal → IsPGroup 2 N → N = ⊥ :=
    normal_pGroup_quot_pCore_eq_bot
  have hnc₁ : ∃ a b : R ⧸ O, a * b ≠ b * a := exists_not_comm_quot_pCore hT hcl h4
  have hZodd := odd_card_center hO2
  set Z : Subgroup (R ⧸ O) := Subgroup.center (R ⧸ O) with hZ
  have hWCb : IsWC (T₁.map (QuotientGroup.mk' Z)) :=
    hT₁wc.map_quotient_central_odd Z le_rfl hZodd
  have h4b : 4 ≤ Nat.card (T₁.map (QuotientGroup.mk' Z)) :=
    four_le_card_map_central_odd hT₁wc.1 Z hZodd h4
  have hKb : Subgroup.normalClosure
      ((T₁.map (QuotientGroup.mk' Z) : Subgroup ((R ⧸ O) ⧸ Z)) : Set ((R ⧸ O) ⧸ Z)) = ⊤ := by
    rw [Subgroup.coe_map, ← Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _), hcl₁,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hrad := solvable_radical_bot_quotient hT₁wc h4 hcl₁ hO2
  have hsimple : IsSimpleGroup ((R ⧸ O) ⧸ Z) := h215 _ _ hWCb h4b hKb hrad
  have hbot : T₁.map (QuotientGroup.mk' Z) ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at h4b
    omega
  have hnab : ∃ a b : (R ⧸ O) ⧸ Z, a * b ≠ b * a := by
    by_contra hcomm
    push Not at hcomm
    have hsolv : Group.IsSolvable (⊤ : Subgroup ((R ⧸ O) ⧸ Z)) :=
      Group.isSolvable_of_comm fun a b => Subtype.ext (hcomm a b)
    have htop := hrad ⊤ inferInstance hsolv
    have hb : T₁.map (QuotientGroup.mk' Z) = ⊥ := by
      rw [eq_bot_iff]
      intro x _
      rw [← htop]
      exact Subgroup.mem_top x
    exact hbot hb
  have hlt : Nat.card ((R ⧸ O) ⧸ Z) < n :=
    lt_of_le_of_lt (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective Z)) hn
  obtain ⟨hlist, htrans⟩ := hInd _ hlt hnab _ hWCb h4b
  have hTmap : T.map (jMap R) = T₁.map (QuotientGroup.mk' Z) := by
    rw [hT₁, jMap, Subgroup.map_map]
  rw [hTmap]
  refine ⟨hsimple, hlist, hWCb, h4b, htrans, ?_⟩
  have hTZ : T₁ ⊓ Z = ⊥ := inf_center_eq_bot_of_not_comm hT₁wc hcl₁ hnc₁
  refine le_antisymm ?_ fun t ht => ⟨ht.1, pCore_le_ker_jMap ht.2⟩
  rintro t ⟨htT, htk⟩
  refine ⟨htT, ?_⟩
  have hz : QuotientGroup.mk' O t ∈ Z := (QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 htk)
  have hm : QuotientGroup.mk' O t ∈ T₁ ⊓ Z := ⟨Subgroup.mem_map_of_mem _ htT, hz⟩
  rw [hTZ, Subgroup.mem_bot] at hm
  exact (QuotientGroup.eq_one_iff t).1 hm

end CFSG.CGT.T75P
