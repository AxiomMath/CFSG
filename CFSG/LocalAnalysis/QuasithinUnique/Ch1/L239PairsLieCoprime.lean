module

public import CFSG.LocalAnalysis.SignalizerFunctor.AmbientCommutators
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Frattini.Core
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.NormalizerLeNormalizerCentralizer
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Frattini

public section

namespace CFSG.QuasithinUnique.Vol2Native.L239.Lie

open scoped commutatorElement IsMulCommutative

section Coprime

variable {G : Type*} [Group G]

theorem le_of_le_sup_commutator_of_isPGroup {p : ℕ} [Fact p.Prime] {Y N Z : Subgroup G} [Finite Y]
    (hY : IsPGroup p Y) (hNY : N ≤ Y) (hZY : Z ≤ Y)
    (hZn : Y ≤ Subgroup.normalizer (Z : Set G))
    (h : N ≤ Z ⊔ ⁅N, Y⁆) : N ≤ Z := by
  have hZnormal : (Z.subgroupOf Y).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hZY).2 hZn
  set Z' : Subgroup ↥Y := Z.subgroupOf Y with hZ'
  set N' : Subgroup ↥Y := N.subgroupOf Y with hN'
  have hnil : Group.IsNilpotent ↥Y := hY.isNilpotent
  have hnilq : Group.IsNilpotent (↥Y ⧸ Z') := Group.nilpotent_quotient_of_nilpotent Z'
  have hmap : (Z' ⊔ ⁅N', ⊤⁆).map Y.subtype = Z ⊔ ⁅N, Y⁆ := by
    rw [Subgroup.map_sup, Subgroup.map_commutator, hZ', hN',
      Subgroup.map_subgroupOf_eq_of_le hZY, Subgroup.map_subgroupOf_eq_of_le hNY,
      Subgroup.map_top, Subgroup.range_subtype]
  have h' : N' ≤ Z' ⊔ ⁅N', ⊤⁆ := by
    intro x hx
    have hx1 : (x : G) ∈ Z ⊔ ⁅N, Y⁆ := h hx
    rw [← hmap] at hx1
    obtain ⟨y, hy, hyx⟩ := hx1
    have : y = x := Subtype.ext hyx
    rwa [this] at hy
  let φ : ↥Y →* ↥Y ⧸ Z' := QuotientGroup.mk' Z'
  have hφs : Function.Surjective φ := QuotientGroup.mk'_surjective Z'
  have hZφ : Z'.map φ = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    exact le_of_eq (QuotientGroup.ker_mk' Z').symm
  have hq : N'.map φ ≤ ⁅N'.map φ, ⊤⁆ := by
    have h1 := Subgroup.map_mono (f := φ) h'
    rw [Subgroup.map_sup, Subgroup.map_commutator, hZφ, Subgroup.map_top_of_surjective φ hφs,
      bot_sup_eq] at h1
    exact h1
  have hk : ∀ k, N'.map φ ≤ (⊤ : Subgroup (↥Y ⧸ Z')).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact hq.trans (Subgroup.commutator_mono ih le_rfl)
  have hbot : N'.map φ = ⊥ := by
    refine le_bot_iff.1 ?_
    have := hk (Group.nilpotencyClass (↥Y ⧸ Z'))
    rwa [Subgroup.lowerCentralSeries_nilpotencyClass] at this
  have hker : N' ≤ Z' := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    exact hbot
  intro n hn
  have := hker (show (⟨n, hNY hn⟩ : ↥Y) ∈ N' from hn)
  exact this

theorem eq_of_sup_commutator_eq {p : ℕ} [Fact p.Prime] {Q H : Subgroup G} [Finite Q]
    (hQ : IsPGroup p Q) (hHQ : H ≤ Q) (h : H ⊔ ⁅Q, Q⁆ = Q) : H = Q := by
  have : Fact (IsPGroup p Q) := ⟨hQ⟩
  have hcomm : (_root_.commutator ↥Q).map Q.subtype = ⁅Q, Q⁆ := by
    rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  have hsup : H.subgroupOf Q ⊔ _root_.commutator ↥Q = ⊤ := by
    apply Subgroup.map_injective Q.subtype_injective
    rw [Subgroup.map_sup, hcomm, Subgroup.map_subgroupOf_eq_of_le hHQ, h, Subgroup.map_top,
      Subgroup.range_subtype]
  have hle : H.subgroupOf Q ⊔ _root_.commutator ↥Q ≤ H.subgroupOf Q ⊔ frattini ↥Q :=
    sup_le_sup_left (CFSG.commutator_le_frattini_of_isPGroup (p := p)) _
  have hsup' : H.subgroupOf Q ⊔ frattini ↥Q = ⊤ := top_le_iff.1 (hsup ▸ hle)
  have htop : H.subgroupOf Q = ⊤ := frattini_nongenerating_of_isPGroup (p := p) _ hsup'
  refine le_antisymm hHQ fun x hx => ?_
  have : (⟨x, hx⟩ : ↥Q) ∈ H.subgroupOf Q := htop ▸ Subgroup.mem_top _
  exact this

theorem isPGroup_three_zpowers {t : G} (ht : orderOf t = 3) :
    IsPGroup 3 (Subgroup.zpowers t) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])

theorem zpowers_le_centralizer_of_commutator_le [Finite G] {Q : Subgroup G} (hQ : IsPGroup 2 Q)
    {t : G} (ht : orderOf t = 3) (htQ : t ∈ Subgroup.normalizer (Q : Set G))
    (h : ⁅Q, Subgroup.zpowers t⁆ ≤ ⁅Q, Q⁆) :
    Subgroup.zpowers t ≤ Subgroup.centralizer (Q : Set G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : Subgroup.zpowers t ≤ Subgroup.normalizer (Q : Set G) := by
    rw [Subgroup.zpowers_le]; exact htQ
  have hfac := CFSG.SignalizerFunctor.Helpers.coprime_normalized_commutator_factorization 3
    Nat.prime_three (Subgroup.zpowers t) Q (isPGroup_three_zpowers ht) hA (coprime_three_card hQ)
  have hsup : (Q ⊓ Subgroup.centralizer (Subgroup.zpowers t : Set G)) ⊔ ⁅Q, Q⁆ = Q := by
    refine le_antisymm (sup_le inf_le_left (Subgroup.commutator_le_self Q)) ?_
    calc Q = ⁅Q, Subgroup.zpowers t⁆ ⊔ (Q ⊓ Subgroup.centralizer (Subgroup.zpowers t : Set G)) :=
            hfac.symm
        _ ≤ ⁅Q, Q⁆ ⊔ (Q ⊓ Subgroup.centralizer (Subgroup.zpowers t : Set G)) :=
            sup_le_sup_right h _
        _ = (Q ⊓ Subgroup.centralizer (Subgroup.zpowers t : Set G)) ⊔ ⁅Q, Q⁆ := sup_comm _ _
  have hQfin : Finite Q := Finite.of_injective _ Q.subtype_injective
  have heq := eq_of_sup_commutator_eq (p := 2) hQ inf_le_left hsup
  have hQc : Q ≤ Subgroup.centralizer (Subgroup.zpowers t : Set G) := by
    rw [← heq]; exact inf_le_right
  intro a ha
  rw [Subgroup.mem_centralizer_iff]
  intro q hq
  have := Subgroup.mem_centralizer_iff.1 (hQc hq) a ha
  exact this.symm

end Coprime

end CFSG.QuasithinUnique.Vol2Native.L239.Lie
