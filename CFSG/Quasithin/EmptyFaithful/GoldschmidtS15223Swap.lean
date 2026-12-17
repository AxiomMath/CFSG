module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.AppCOffender
public import CFSG.Quasithin.Background.C2Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.GroupTheory.ElementaryAbelianTransport_2
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace CFSG.Quasithin.S15223

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

variable {G : Type} [Group G] [Finite G]

theorem swap_inf_blockU_eq_bot {X A : Subgroup G} (hX : IsShort2 X) (h5 : IsAltType X 5)
    (hAe : IsElemAbelian 2 A) {a : G} (haA : a ∈ A) (hc : ⁅X, conjByElt a X⁆ = ⊥) :
    A ⊓ blockU X = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨huA, huU⟩
  have hUX : blockU X ≤ X := (H13.Ch4.G2Ru.blockU_le_blockQ hX).trans (Setup.Campbell.blockQ_le_self X)
  have hau : a * u = u * a := LocalAnalysis.RankThreeTheoremC.parity_comm hAe haA huA
  have hconj : u ∈ conjByElt a X := by
    rw [mem_conjByElt]
    have : a⁻¹ * u * a = u := by rw [mul_assoc, ← hau]; group
    rw [this]
    exact hUX huU
  rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer] at hc
  have hZ : u ∈ blockZ X := ⟨huU, hc hconj⟩
  rw [AppC.blockZ_eq_bot_of_alt5 hX h5] at hZ
  exact hZ

theorem le_normalizer_of_isMaxElemAbelian_alt5 {X Q A : Subgroup G}
    (hX : IsShort2 X) (h5 : IsAltType X 5)
    (hcomm : ∀ g ∈ A, g ∉ Subgroup.normalizer (X : Set G) → ⁅X, conjByElt g X⁆ = ⊥)
    (hind : ∀ a ∈ A, ∀ b ∈ A, a ∉ Subgroup.normalizer (X : Set G) →
      b ∉ Subgroup.normalizer (X : Set G) → a⁻¹ * b ∈ Subgroup.normalizer (X : Set G))
    (hAQ : IsMaxElemAbelian Q A) (hUQ : blockU X ≤ Q) :
    A ≤ Subgroup.normalizer (X : Set G) := by
  by_contra hA
  obtain ⟨a, haA, haN⟩ : ∃ a ∈ A, a ∉ Subgroup.normalizer (X : Set G) := by
    by_contra h
    push Not at h
    exact hA h
  set N := Subgroup.normalizer (X : Set G)
  have hAe : IsElemAbelian 2 A := hAQ.2.1
  have hUe : IsElemAbelian 2 (blockU X) := AppC.isElemAbelian_blockU hX
  obtain ⟨α, hα, hαk, -⟩ := id h5
  obtain ⟨P, -⟩ := AppC.exists_a5pi hX h5 α hα hαk
  have hcardA : Nat.card A ≤ 2 * Nat.card ↥(A ⊓ N) :=
    swap_card_le_two_mul_inf haA fun b hb hbN => hind a haA b hb haN hbN
  have hA0e : IsElemAbelian 2 (A ⊓ N) := Fan86.Sigma3.elem_mono inf_le_left hAe
  have hπ : Nat.card ↥(P.toPiData.im (A ⊓ N)) ≤ 4 := by
    obtain ⟨hsq, hc⟩ := P.toPiData.im_elemAbelian hA0e
    obtain ⟨_, -, _, -, -, hcard, -⟩ := AppC.exists_four_card _ hsq hc
    rw [hcard]
    exact Finset.card_le_four
  have hA0K : Nat.card ↥(A ⊓ N) ≤ 4 * Nat.card ↥(A ⊓ Subgroup.centralizer (blockU X : Set G)) := by
    have h1 := P.toPiData.card_im_mul (A := A ⊓ N) inf_le_right
    have h2 : Nat.card ↥(A ⊓ N ⊓ Subgroup.centralizer (blockU X : Set G)) ≤
        Nat.card ↥(A ⊓ Subgroup.centralizer (blockU X : Set G)) :=
      Subgroup.card_le_of_le (inf_le_inf_right _ inf_le_left)
    rw [← h1]
    exact Nat.mul_le_mul hπ h2
  have hAU : A ⊓ blockU X = ⊥ := swap_inf_blockU_eq_bot hX h5 hAe haA (hcomm a haA haN)
  have hKe : IsElemAbelian 2 (A ⊓ Subgroup.centralizer (blockU X : Set G)) :=
    Fan86.Sigma3.elem_mono inf_le_left hAe
  have hKU : ∀ k ∈ A ⊓ Subgroup.centralizer (blockU X : Set G), ∀ u ∈ blockU X,
      k * u = u * k := fun k hk u hu => (Subgroup.mem_centralizer_iff.1 hk.2 u hu).symm
  have hEe := B2F.isElemAbelian_sup_of_commute hKe hUe hKU
  have hEQ : (A ⊓ Subgroup.centralizer (blockU X : Set G)) ⊔ blockU X ≤ Q :=
    sup_le (inf_le_left.trans hAQ.1) hUQ
  have hE := hAQ.2.2 _ hEQ hEe
  have hcardE := card_sup_mul_card_inf_of_comm hKU
  have hKU1 : Nat.card ↥((A ⊓ Subgroup.centralizer (blockU X : Set G)) ⊓ blockU X) = 1 := by
    have : (A ⊓ Subgroup.centralizer (blockU X : Set G)) ⊓ blockU X = ⊥ :=
      eq_bot_iff.2 ((inf_le_inf_right _ inf_le_left).trans hAU.le)
    rw [this]
    exact Subgroup.card_bot
  rw [hKU1, P.toPiData.card_blockU] at hcardE
  have hKpos : 0 < Nat.card ↥(A ⊓ Subgroup.centralizer (blockU X : Set G)) := Nat.card_pos
  omega

end CFSG.Quasithin.S15223
