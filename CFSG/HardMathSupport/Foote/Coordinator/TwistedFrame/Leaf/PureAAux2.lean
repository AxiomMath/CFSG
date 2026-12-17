module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Leaf.PureAAux1
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction
open CFSG.LieType.Steinberg.Adjoint
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
open CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame
open scoped commutatorElement

set_option linter.unusedSectionVars false

section SL2

variable {K : Type} [Field K]

end SL2


section Pure

variable {τ : Tag} {K : Type} [Field K]

theorem comm_Uneg_Uθ_pow_ne_one (p : ℕ) [Fact p.Prime] [CharP K p] {a w : K} (ha : a ≠ 0)
    (hw : w ≠ 0) (k : ℕ) :
    ⁅pinnedX τ K (-highRoot τ) a, pinnedX τ K (highRoot τ) w⁆ ^ p ^ k ≠ 1 := by
  obtain ⟨ε, hε, hv⟩ := exists_rootSL2_vSL_eq (K := K) (isRoot_highRoot τ)
  have hε0 : ε ≠ 0 := by
    intro h; rw [h, zero_mul] at hε; exact zero_ne_one hε
  set e := (pinnedData τ (highRoot τ)).2.2 with he
  have hee : e • (e • w) = w := by
    rcases pinnedSign_eq τ (highRoot τ) with h | h <;> rw [← he] at h <;> rw [h] <;> simp
  have hew : e • w ≠ 0 := by
    intro h0
    apply hw
    rw [← hee, h0, smul_zero]
  have h1 : pinnedX τ K (-highRoot τ) a = rootSL2 τ K (highRoot τ) (vSL (ε * a)) := by
    rw [hv, ← mul_assoc, hε, one_mul]
  have h2 : pinnedX τ K (highRoot τ) w = rootSL2 τ K (highRoot τ) (uSL (e • w)) := by
    rw [rootSL2_uSL_eq, hee]
  rw [h1, h2, ← map_commutatorElement, ← map_pow]
  intro h
  exact comm_vSL_uSL_pow_ne_one p (mul_ne_zero (mul_ne_zero hε0 ha) hew) k
    (CFSG.RankThree.Chevalley.rootSL2_injective_of_field _ (by rwa [map_one]))

theorem commute_of_special_special (p : ℕ) [Fact p.Prime] [CharP K p]
    {Qm : Subgroup (ModGL τ K)} (hQm : ∀ x ∈ Qm, ∃ k : ℕ, x ^ p ^ k = 1)
    {C : Subgroup (ModGL τ K)} (hCQ : C ≤ Qθ τ K) {r : ModGL τ K}
    (hr : r ∈ Qθ τ K)
    (hC : ∀ u ∈ Heis.Uneg τ K, ∀ d ∈ C, ⁅u, d⁆ ∈ Qm)
    (hCr : ∀ u ∈ Heis.Uneg τ K, ∀ d ∈ conjSub r⁻¹ C, ⁅u, d⁆ ∈ Qm) :
    ∀ d ∈ C, r * d = d * r := by
  intro d hd
  have hs := heisCoord_spec τ K
  have hdQ : d ∈ Qθ τ K := hCQ hd
  have hrinv : r⁻¹ ∈ Qθ τ K := inv_mem hr
  have hrd : r⁻¹ * d ∈ Qθ τ K := mul_mem hrinv hdQ
  have hd₂Q : r⁻¹ * d * r ∈ Qθ τ K := mul_mem hrd hr
  have hd₂ : r⁻¹ * d * r ∈ conjSub r⁻¹ C := by
    rw [mem_conjSub_iff]
    have e : (r⁻¹)⁻¹ * (r⁻¹ * d * r) * r⁻¹ = d := by group
    rw [e]
    exact hd
  have hcoord₂ : heisCoord τ K (r⁻¹ * d * r) = heisCoord τ K d := by
    rw [hs.mul _ hrd _ hr, hs.mul _ hrinv _ hdQ, heisCoord_inv hr]
    abel
  have hyU : d⁻¹ * (r⁻¹ * d * r) ∈ Uθ τ K := by
    refine (hs.eq_zero_iff _ (mul_mem (inv_mem hdQ) hd₂Q)).1 ?_
    rw [hs.mul _ (inv_mem hdQ) _ hd₂Q, heisCoord_inv hdQ, hcoord₂]
    abel
  obtain ⟨w, hw⟩ := mem_rootSubgroup.1 hyU
  by_cases hw0 : w = 0
  · subst hw0
    rw [pinnedX_zero] at hw
    have : r⁻¹ * d * r = d := by
      calc r⁻¹ * d * r = d * (d⁻¹ * (r⁻¹ * d * r)) := by group
        _ = d := by rw [← hw]; group
    calc r * d = r * (r⁻¹ * d * r) := by rw [this]
      _ = d * r := by group
  · exfalso
    have hu : pinnedX τ K (-highRoot τ) (1 : K) ∈ Heis.Uneg τ K :=
      mem_rootSubgroup.2 ⟨1, rfl⟩
    have h1 := hC _ hu d hd
    have h2 := hCr _ hu _ hd₂
    set u := pinnedX τ K (-highRoot τ) (1 : K) with hu_def
    set y := d⁻¹ * (r⁻¹ * d * r) with hy_def
    have hd₂eq : r⁻¹ * d * r = d * y := by rw [hy_def]; group
    have key : d * ⁅u, y⁆ * d⁻¹ = ⁅u, d⁆⁻¹ * ⁅u, r⁻¹ * d * r⁆ := by
      rw [hd₂eq]
      simp only [commutatorElement_def]
      group
    have hmem : d * ⁅u, y⁆ * d⁻¹ ∈ Qm := by
      rw [key]
      exact mul_mem (inv_mem h1) h2
    obtain ⟨k, hk⟩ := hQm _ hmem
    rw [conj_pow] at hk
    have hk' : ⁅u, y⁆ ^ p ^ k = 1 := by
      have : d * ⁅u, y⁆ ^ p ^ k * d⁻¹ = 1 := hk
      calc ⁅u, y⁆ ^ p ^ k = d⁻¹ * (d * ⁅u, y⁆ ^ p ^ k * d⁻¹) * d := by group
        _ = 1 := by rw [this]; group
    rw [← hw] at hk'
    exact comm_Uneg_Uθ_pow_ne_one p one_ne_zero hw0 k hk'

theorem pPower_of_mem_conj_Qθ [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m₀ : ModGL τ K) :
    ∀ x ∈ conjSub m₀ (Qθ τ K), ∃ k : ℕ, x ^ p ^ k = 1 := by
  intro x hx
  have hq : m₀⁻¹ * x * m₀ ∈ Qθ τ K := mem_conjSub_iff.1 hx
  have hpos : m₀⁻¹ * x * m₀ ∈ posUnipotent τ K := parabolicRadical_le_posUnipotent _ hq
  have hpg := ((positive_root_triangularity.{0, 0} τ).2 K p).2.1
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hpg) ⟨m₀⁻¹ * x * m₀, hpos⟩
  refine ⟨k, ?_⟩
  have h1 : (⟨m₀⁻¹ * x * m₀, hpos⟩ : posUnipotent τ K) ^ p ^ k = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one _
  have h2 : (m₀⁻¹ * x * m₀) ^ p ^ k = 1 := by
    have := congrArg Subtype.val h1
    simpa using this
  have e : x = m₀ * (m₀⁻¹ * x * m₀) * m₀⁻¹ := by group
  rw [e, conj_pow, h2]
  group

theorem pure_of_center (hdat : DichData τ) [Finite K]
    {X : Subgroup (ModGL τ K)} (hU : Uθ τ K ≤ X) (hV : Heis.Uneg τ K ≤ X)
    (hZ : ∀ d ∈ X ⊓ Qθ τ K, (∀ r ∈ X ⊓ Qθ τ K, r * d = d * r) → d ∈ Uθ τ K)
    {g : ModGL τ K} (hg : g ∈ adjointGroup τ K)
    (hC : conjSub g (Uθ τ K) ≤ X ⊓ Qθ τ K) :
    ∃ x ∈ X, conjSub g (Uθ τ K) = conjSub x (Uθ τ K) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨m₀, hm₀mem, hconj⟩ := exists_swap hdat K
  have hm₀G : m₀ ∈ adjointGroup τ K := by
    have h1 : Uθ τ K ≤ adjointGroup τ K := rootSubgroup_le_adjointGroup _
    have h2 : Heis.Uneg τ K ≤ adjointGroup τ K := rootSubgroup_le_adjointGroup _
    exact (sup_le h1 h2) hm₀mem
  have hm₀X : m₀ ∈ X := (sup_le hU hV) hm₀mem
  have hQm := pPower_of_mem_conj_Qθ (τ := τ) (K := K) p m₀
  by_cases hall : ∀ d ∈ conjSub g (Uθ τ K), d ∈ Uθ τ K
  ·
    refine ⟨1, one_mem _, ?_⟩
    have hgP : g ∈ Pθ τ K := mem_Pθ_of_conj_le τ K hg fun d hd => hall d hd
    rw [conjSub_one]
    exact Heis.conjSub_eq_of_mem_normalizer (Pθ_le_normalizer_Uθ τ K hgP)
  · push Not at hall
    obtain ⟨d, hd, hdU⟩ := hall
    have hdXQ : d ∈ X ⊓ Qθ τ K := hC hd
    obtain ⟨r, hrXQ, hrd⟩ : ∃ r ∈ X ⊓ Qθ τ K, r * d ≠ d * r := by
      by_contra hcon
      push Not at hcon
      exact hdU (hZ d hdXQ hcon)
    have hrX : r ∈ X := hrXQ.1
    have hrQ : r ∈ Qθ τ K := hrXQ.2
    have hCX : conjSub g (Uθ τ K) ≤ X := fun x hx => (hC hx).1
    have hCQ : conjSub g (Uθ τ K) ≤ Qθ τ K := fun x hx => (hC hx).2
    have hCrX : conjSub r⁻¹ (conjSub g (Uθ τ K)) ≤ X :=
      EqTopAux.conjSub_le_of_mem_of_le' (inv_mem hrX) hCX
    have hLong1 : IsLongRootSubgroup τ K (conjSub g (Uθ τ K)) := ⟨g, hg, rfl⟩
    have hrG : r ∈ adjointGroup τ K := Qθ_le_adjointGroup τ K hrQ
    have hLong2 : IsLongRootSubgroup τ K (conjSub r⁻¹ (conjSub g (Uθ τ K))) :=
      ⟨r⁻¹ * g, mul_mem (inv_mem hrG) hg, by rw [conjSub_mul]⟩
    have hopp : ∀ {B : Subgroup (ModGL τ K)}, B ≤ X →
        (∃ m ∈ Heis.Uneg τ K ⊔ B, conjSub m (Heis.Uneg τ K) = B) →
        ∃ x ∈ X, B = conjSub x (Uθ τ K) := by
      intro B hBX ⟨m, hm, hmB⟩
      refine ⟨m * m₀, mul_mem ((sup_le hV hBX) hm) hm₀X, ?_⟩
      rw [conjSub_mul, hconj, hmB]
    rcases mirror_dichotomy hdat K hm₀G hconj hLong1 with h1 | h1
    · rcases mirror_dichotomy hdat K hm₀G hconj hLong2 with h2 | h2
      · exact absurd (commute_of_special_special p hQm hCQ hrQ h1 h2 d hd) hrd
      · obtain ⟨x, hx, hxe⟩ := hopp hCrX h2
        refine ⟨r * x, mul_mem hrX hx, ?_⟩
        rw [conjSub_mul, ← hxe, ← conjSub_mul, mul_inv_cancel, conjSub_one]
    · obtain ⟨x, hx, hxe⟩ := hopp hCX h1
      exact ⟨x, hx, hxe⟩

end Pure

theorem pure_of_center_sup {τ : Tag} (hdat : DichData τ) {K : Type} [Field K] [Finite K]
    {X₁ X₂ : Subgroup (ModGL τ K)}
    (hcomm : ∀ x ∈ X₁, ∀ y ∈ X₂, x * y = y * x) (hU : Uθ τ K ≤ X₁)
    (hV : Heis.Uneg τ K ≤ X₁)
    (hZ : ∀ d ∈ (X₁ ⊔ X₂) ⊓ Qθ τ K,
      (∀ r ∈ (X₁ ⊔ X₂) ⊓ Qθ τ K, r * d = d * r) → d ∈ Uθ τ K)
    {g : ModGL τ K} (hg : g ∈ adjointGroup τ K)
    (hC : conjSub g (Uθ τ K) ≤ (X₁ ⊔ X₂) ⊓ Qθ τ K) :
    ∃ x ∈ X₁, conjSub g (Uθ τ K) = conjSub x (Uθ τ K) := by
  obtain ⟨x, hx, hxe⟩ := pure_of_center hdat (le_sup_of_le_left hU) (le_sup_of_le_left hV) hZ hg hC
  obtain ⟨a, ha, b, hb, rfl⟩ := Solomon.Coordinator.i224_mem_sup_of_comm hcomm hx
  refine ⟨a, ha, ?_⟩
  have hbU : conjSub b (Uθ τ K) = Uθ τ K :=
    conjSub_eq_of_mem_normalizer (mem_normalizer_of_commutes fun u hu =>
      (hcomm u (hU hu) b hb).symm)
  rw [hxe, conjSub_mul, hbU]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux
