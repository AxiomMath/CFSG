module

public import CFSG.LocalAnalysis.ComponentClassification.SolMaxSig32F

public section

namespace CFSG.ComponentClassification.SolMax.L32

open CFSG Subgroup Equiv

variable {X : Type} [Group X]

theorem card_map_mk_eq_index {Y H : Subgroup X} :
    Nat.card ((H.subgroupOf Y).map (QuotientGroup.mk' (pPrimeCore 2 ↥Y))) =
      ((pPrimeCore 2 ↥Y).subgroupOf (H.subgroupOf Y)).index := by
  rw [← MonoidHom.domRestrict_range, ← Subgroup.index_ker, MonoidHom.ker_domRestrict,
    QuotientGroup.ker_mk']

theorem dvd_or_dvd_of_le_sup [Finite X] {Y A B L : Subgroup X} (hA : A ≤ Y)
    (hAp : IsPComponent 2 (A.subgroupOf Y)) (hB : B ≤ Y) (hBp : IsPComponent 2 (B.subgroupOf Y))
    (hLAB : L ≤ A ⊔ B) {p : ℕ} (hp : p.Prime) (hpL : p ∣ Nat.card (↥L ⧸ pPrimeCore 2 ↥L)) :
    p ∣ Nat.card (↥A ⧸ pPrimeCore 2 ↥A) ∨ p ∣ Nat.card (↥B ⧸ pPrimeCore 2 ↥B) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set π := QuotientGroup.mk' (pPrimeCore 2 ↥Y) with hπ
  have hLY : L ≤ Y := hLAB.trans (sup_le hA hB)
  have hcomp : ∀ P : Subgroup X, P ≤ Y → IsPComponent 2 (P.subgroupOf Y) →
      Nat.card ((P.subgroupOf Y).map π) = Nat.card (↥P ⧸ pPrimeCore 2 ↥P) := by
    intro P hP hPp
    obtain ⟨-, -, hs, -, -⟩ := id hPp
    rw [hπ, card_map_mk_eq_index]
    have h1 : (pPrimeCore 2 ↥Y).subgroupOf (P.subgroupOf Y) = pPrimeCore 2 ↥(P.subgroupOf Y) := by
      have h2 := UnbalancedCorr.map_pPrimeCore_eq_inf_of_isSubnormal hs
      calc (pPrimeCore 2 ↥Y).subgroupOf (P.subgroupOf Y) =
          (P.subgroupOf Y ⊓ pPrimeCore 2 ↥Y).subgroupOf (P.subgroupOf Y) :=
            (inf_subgroupOf_left _ _).symm
        _ = ((pPrimeCore 2 ↥(P.subgroupOf Y)).map (P.subgroupOf Y).subtype).subgroupOf
            (P.subgroupOf Y) := by rw [h2]
        _ = pPrimeCore 2 ↥(P.subgroupOf Y) :=
            comap_map_eq_self_of_injective (P.subgroupOf Y).subtype_injective _
    rw [h1]
    change Nat.card (↥(P.subgroupOf Y) ⧸ pPrimeCore 2 ↥(P.subgroupOf Y)) = _
    exact Nat.card_congr (Sol78.coreQuotCongr (subgroupOfEquivOfLe hP)).toEquiv
  have hLimg : p ∣ Nat.card ((L.subgroupOf Y).map π) := by
    rw [hπ, card_map_mk_eq_index]
    have hle : (pPrimeCore 2 ↥Y).subgroupOf (L.subgroupOf Y) ≤ pPrimeCore 2 ↥(L.subgroupOf Y) := by
      have : (pPrimeCore 2 ↥Y).Normal := pPrimeCore_normal
      refine le_sSup ⟨inferInstance, ?_⟩
      have h1 : Nat.card ↥((pPrimeCore 2 ↥Y).subgroupOf (L.subgroupOf Y)) ∣
          Nat.card ↥(pPrimeCore 2 ↥Y) := by
        rw [← card_map_of_injective (L.subgroupOf Y).subtype_injective, subgroupOf_map_subtype]
        exact card_dvd_of_le inf_le_left
      exact Nat.Coprime.coprime_dvd_right h1 pPrimeCore_coprime_card
    refine dvd_trans ?_ (Subgroup.index_dvd_of_le hle)
    change p ∣ Nat.card (↥(L.subgroupOf Y) ⧸ pPrimeCore 2 ↥(L.subgroupOf Y))
    rw [Nat.card_congr (Sol78.coreQuotCongr (subgroupOfEquivOfLe hLY)).toEquiv]
    exact hpL
  have hLle : (L.subgroupOf Y).map π ≤ (A.subgroupOf Y).map π ⊔ (B.subgroupOf Y).map π := by
    rw [← Subgroup.map_sup, ← subgroupOf_sup hA hB]
    exact map_mono fun y hy => mem_subgroupOf.mpr (hLAB (mem_subgroupOf.mp hy))
  by_cases hAB : A = B
  · subst hAB
    left
    rw [sup_idem] at hLle
    rw [← hcomp A hA hAp]
    exact dvd_trans hLimg (card_dvd_of_le hLle)
  have hne : A.subgroupOf Y ≠ B.subgroupOf Y := fun h => by
    rw [subgroupOf_inj, inf_of_le_left hA, inf_of_le_left hB] at h
    exact hAB h
  obtain ⟨-, -, hc, -⟩ :=
    (CatalogueBPrimeJoin.distinct_p_components_core_commutation 2 Nat.prime_two _ _ hAp hBp).2 hne
  have hcomm : (A.subgroupOf Y).map π ≤ centralizer ((B.subgroupOf Y).map π : Set _) := by
    rw [← commutator_eq_bot_iff_le_centralizer, ← map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
    obtain ⟨-, -, hs, -, -⟩ := id hAp
    refine hc.trans (inf_le_left.trans ?_)
    rw [UnbalancedCorr.map_pPrimeCore_eq_inf_of_isSubnormal hs]
    exact inf_le_right
  set Ab := (A.subgroupOf Y).map π with hAbdef
  set Bb := (B.subgroupOf Y).map π with hBbdef
  have hc' : ∀ (a : ↥Ab) (b : ↥Bb), Commute (Ab.subtype a) (Bb.subtype b) := fun a b =>
    (mem_centralizer_iff.mp (hcomm a.2) b b.2).symm
  have hrange : (MonoidHom.noncommCoprod Ab.subtype Bb.subtype hc').range = Ab ⊔ Bb := by
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  have hdvd : Nat.card ↥(Ab ⊔ Bb) ∣ Nat.card ↥Ab * Nat.card ↥Bb := by
    rw [← hrange, ← Nat.card_prod]
    exact Subgroup.card_range_dvd _
  have h1 : p ∣ Nat.card ↥Ab * Nat.card ↥Bb :=
    dvd_trans (dvd_trans hLimg (card_dvd_of_le hLle)) hdvd
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · left
    rw [← hcomp A hA hAp]
    exact h
  · right
    rw [← hcomp B hB hBp]
    exact h

end CFSG.ComponentClassification.SolMax.L32
