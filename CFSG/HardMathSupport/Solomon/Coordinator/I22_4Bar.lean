module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.GLTheoremB.Lemma99Setup
public import CFSG.Quasithin.Background.B1More13A
public import CFSG.HardMathSupport.Solomon.Coordinator.I22_4Basic
import CFSG.Shared.Assembly.Subnormal

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

section Pre

variable {G : Type*} [Group G]

@[expose] def i224Pre (p : ℕ) (X : Subgroup G) (T : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) :
    Subgroup G :=
  (T.comap (QuotientGroup.mk' (GLAPPrimeCore p ↥X))).map X.subtype

theorem mem_i224Pre {p : ℕ} {X : Subgroup G} {T : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)} {x : G} :
    x ∈ i224Pre p X T ↔ ∃ hx : x ∈ X, QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨x, hx⟩ ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

theorem barX_le_of_pre {p : ℕ} {X S : Subgroup G} {T : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)}
    (h : S ≤ i224Pre p X T) : barX p X S ≤ T := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hx, hT⟩ := mem_i224Pre.1 (h ((Subgroup.mem_subgroupOf).1 hs))
  exact hT

end Pre

section Rank

variable {G : Type*} [Group G] [Finite G]

theorem i224_card_le_iff {p : ℕ} (hp : p.Prime) {A E : Subgroup G} (hA : IsElemAbelian p A)
    (hE : IsElemAbelian p E) :
    CFSG.Open.pRank p A - 1 ≤ CFSG.Open.pRank p E ↔ Nat.card A ≤ p * Nat.card E := by
  obtain ⟨a, ha⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hA
  obtain ⟨e, he⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hE
  rw [i224_pRank_eq hp hA ha, i224_pRank_eq hp hE he, ha, he, ← pow_succ',
    Nat.pow_le_pow_iff_right hp.one_lt]
  omega

end Rank

section Comp

variable {Ω : Type*} [Group Ω] [Finite Ω]

theorem i224_comm_cj {L : Subgroup Ω} (hL : CFSG.Open.IsComponentOf L ⊤) (g g' : Ω)
    (hne : i224Cj g L ≠ i224Cj g' L) :
    ∀ x ∈ i224Cj g L, ∀ y ∈ i224Cj g' L, x * y = y * x := by
  have hA : CFSG.Open.IsComponentOf (i224Cj g L) ⊤ :=
    CGT.Foote82.BranchAAux.isComponentOf_conj hL (Subgroup.mem_top g)
  have hB : CFSG.Open.IsComponentOf (i224Cj g' L) ⊤ :=
    CGT.Foote82.BranchAAux.isComponentOf_conj hL (Subgroup.mem_top g')
  have hcomm : ⁅i224Cj g L, i224Cj g' L⁆ = ⊥ := by
    rcases CFSG.Quasithin.B113.component_le_or_commutator_eq_bot hA hB.2.1 with h1 | h1
    · rcases CFSG.Quasithin.B113.component_le_or_commutator_eq_bot hB hA.2.1 with h2 | h2
      · exact absurd (le_antisymm h1 h2) hne
      · rw [Subgroup.commutator_comm]
        exact h2
    · exact h1
  intro x hx y hy
  have : ⁅x, y⁆ ∈ (⊥ : Subgroup Ω) := hcomm ▸ Subgroup.commutator_mem_commutator hx hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact this

end Comp

section Normalizer

variable {G : Type*} [Group G] [Finite G]

theorem i224_barX_inf_normalizer {p : ℕ} {X B L : Subgroup G} (hL : GLAPComponent p X L) :
    barX p X B ⊓ Subgroup.normalizer ((barX p X L : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) :
      Set (↥X ⧸ GLAPPrimeCore p ↥X)) =
      barX p X (B ⊓ Subgroup.normalizer (L : Set G)) := by
  apply le_antisymm
  · rintro y ⟨hyB, hyN⟩
    obtain ⟨b, hb, rfl⟩ := hyB
    have hbB : (b : G) ∈ B := (Subgroup.mem_subgroupOf).1 hb
    have hbN : (b : G) ∈ Subgroup.normalizer (L : Set G) := i224_mem_normalizer_of_barX hL b.2 hyN
    exact ⟨b, (Subgroup.mem_subgroupOf).2 ⟨hbB, hbN⟩, rfl⟩
  · exact le_inf (barX_mono p inf_le_left) (barX_le_normalizer inf_le_right)

end Normalizer

end CFSG.HardMathSupport.Solomon.Coordinator
