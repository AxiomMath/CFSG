module

public import CFSG.Quasithin.Background.A3Structure37Schur
public import CFSG.CGT.PushingUpLit.BlocksCommuteQuasi1

public section

namespace CFSG.CGT.PushingUpLit

open CFSG CFSG.RankThree.PartOne
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem perfect_acts_trivially {X Y : Subgroup G} (hY : IsBlockOf Y)
    (hXN : X ≤ Subgroup.normalizer (Y : Set G)) (hperf : ⁅X, X⁆ = X)
    (hcomm : ∀ x ∈ X, ∀ l ∈ Y, ⁅x, l⁆ ∈ oTwoIn Y) :
    ∀ x ∈ X, ∀ u ∈ blockU Y, ⁅x, u⁆ ∈ blockZ Y := by
  classical
  have hUc : ∀ u v : ↥(blockU Y), u * v = v * u := fun u v =>
    Subtype.ext (blockU_commute hY.2 u.2 v.2)
  let _ : CommGroup ↥(blockU Y) := { (inferInstance : Group ↥(blockU Y)) with mul_comm := hUc }
  have hYU : ∀ g ∈ Subgroup.normalizer (Y : Set G), g ∈ Subgroup.normalizer (blockU Y : Set G) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro u
    refine ⟨fun hu => conj_mem_blockU hg hu, fun hu => ?_⟩
    have := conj_mem_blockU (inv_mem hg) hu
    simpa [mul_assoc] using this
  let σ : ↥Y →* MulAut ↥(blockU Y) := (Subgroup.normalizerMonoidHom (blockU Y)).comp
    (Subgroup.inclusion (fun g hg => hYU g (Subgroup.le_normalizer hg)))
  let τ : ↥X →* MulAut ↥(blockU Y) := (Subgroup.normalizerMonoidHom (blockU Y)).comp
    (Subgroup.inclusion (fun g hg => hYU g (hXN hg)))
  have hσval : ∀ (s : ↥Y) (x : ↥(blockU Y)), ((σ s x : ↥(blockU Y)) : G) = s * x * (s : G)⁻¹ :=
    fun s x => Subgroup.normalizerMonoidHom_apply_apply_coe (blockU Y) _ x
  have hτval : ∀ (t : ↥X) (x : ↥(blockU Y)), ((τ t x : ↥(blockU Y)) : G) = t * x * (t : G)⁻¹ :=
    fun t x => Subgroup.normalizerMonoidHom_apply_apply_coe (blockU Y) _ x
  let Zq : Subgroup ↥(blockU Y) := (blockZ Y).subgroupOf (blockU Y)
  have hmemZq : ∀ x : ↥(blockU Y), x ∈ Zq ↔ (x : G) ∈ blockZ Y := fun x => Iff.rfl
  have hσ : ∀ (s : ↥Y) (x : ↥(blockU Y)), x ∈ Zq ↔ σ s x ∈ Zq := by
    intro s x
    rw [hmemZq, hmemZq, hσval]
    refine ⟨fun hx => conj_mem_blockZ (Subgroup.le_normalizer s.2) hx, fun hx => ?_⟩
    have := conj_mem_blockZ (inv_mem (Subgroup.le_normalizer s.2)) hx
    simpa [mul_assoc] using this
  have hτ : ∀ (t : ↥X) (x : ↥(blockU Y)), x ∈ Zq ↔ τ t x ∈ Zq := by
    intro t x
    rw [hmemZq, hmemZq, hτval]
    refine ⟨fun hx => conj_mem_blockZ (hXN t.2) hx, fun hx => ?_⟩
    have := conj_mem_blockZ (inv_mem (hXN t.2)) hx
    simpa [mul_assoc] using this
  have hne : Zq ≠ ⊤ := by
    intro htop
    have : blockU Y ≤ blockZ Y := fun u hu => by
      have : (⟨u, hu⟩ : ↥(blockU Y)) ∈ Zq := by rw [htop]; trivial
      exact this
    exact absurd this (not_le_of_gt (blockZ_lt_of_short hY.2))
  have hirr : ∀ J : Subgroup ↥(blockU Y), Zq ≤ J → (∀ s : ↥Y, ∀ x ∈ J, σ s x ∈ J) →
      J = Zq ∨ J = ⊤ := by
    intro J hZJ hJσ
    have hZ' : blockZ Y ≤ J.map (blockU Y).subtype := by
      intro z hz
      exact ⟨⟨z, blockZ_le_blockU Y hz⟩, hZJ ((hmemZq _).2 hz), rfl⟩
    have hU' : J.map (blockU Y).subtype ≤ blockU Y := by
      rintro _ ⟨v, -, rfl⟩
      exact v.2
    have hN : ∀ g ∈ Y, ∀ n ∈ J.map (blockU Y).subtype, g * n * g⁻¹ ∈ J.map (blockU Y).subtype := by
      rintro g hg _ ⟨v, hv, rfl⟩
      refine ⟨σ ⟨g, hg⟩ v, hJσ ⟨g, hg⟩ v hv, ?_⟩
      rw [Subgroup.coe_subtype, hσval]
    rcases blockU_irred_of_short hY.2 _ hZ' hU' hN with h | h
    · left
      have h2 : (blockZ Y).subgroupOf (blockU Y) = Zq := rfl
      apply Subgroup.map_injective (blockU Y).subtype_injective
      rw [h, ← h2, Subgroup.map_subgroupOf_eq_of_le (blockZ_le_blockU Y)]
    · right
      apply Subgroup.map_injective (blockU Y).subtype_injective
      rw [h, Subgroup.map_top, Subgroup.range_subtype]
  have hcomm' : ∀ (s : ↥Y) (t : ↥X) (x : ↥(blockU Y)),
      σ s (τ t x) * (τ t (σ s x))⁻¹ ∈ Zq := by
    intro s t x
    have hc : ⁅(s : G), (t : G)⁆ ∈ oTwoIn Y := by
      have := inv_mem (hcomm t t.2 s s.2)
      simpa [commutatorElement_def, mul_assoc] using this
    have hv : (t : G) * ((s : G) * x * (s : G)⁻¹) * (t : G)⁻¹ ∈ blockU Y :=
      conj_mem_blockU (hXN t.2) (conj_mem_blockU (Subgroup.le_normalizer s.2) x.2)
    have hcv := blockU_comm_of_short hY.2 _ hv _ hc
    have heq : σ s (τ t x) = τ t (σ s x) := by
      refine Subtype.ext ?_
      rw [hσval, hτval, hτval, hσval]
      have e : (s : G) * ((t : G) * x * (t : G)⁻¹) * (s : G)⁻¹ =
          ⁅(s : G), (t : G)⁆ * ((t : G) * ((s : G) * x * (s : G)⁻¹) * (t : G)⁻¹) *
            ⁅(s : G), (t : G)⁆⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [e, ← hcv]
      group
    rw [heq, mul_inv_cancel]
    exact Zq.one_mem
  have hperf' : commutator ↥X = ⊤ := (Subgroup.isPerfect_iff.2 hperf).commutator_eq_top
  have key := Quasithin.C1Pack.schur_perfect_trivial Zq σ τ hσ hτ hne hirr hcomm' hperf'
  intro a ha u hu
  have := key ⟨a, ha⟩ ⟨u, hu⟩
  rw [hmemZq] at this
  simpa [commutatorElement_def, hτval] using this

end CFSG.CGT.PushingUpLit
