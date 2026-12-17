module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosureLieExcLines
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem exists_dc_moves_line {p : ℕ} [Fact p.Prime] {Γ S A : Subgroup G} (_hSΓ : S ≤ Γ)
    (hAS : A ≤ S) (hA : Nat.card A = p) {c₁ c₂ c₃ c₄ : G}
    (h₁ : c₁ ∈ Subgroup.normalizer (S : Set G)) (h₂ : c₂ ∈ Subgroup.normalizer (S : Set G))
    (h₃ : c₃ ∈ Subgroup.normalizer (S : Set G)) (h₄ : c₄ ∈ Subgroup.normalizer (S : Set G))
    (hΓ₁ : ⁅c₁, c₂⁆ ∈ Γ) (hΓ₂ : ⁅c₃, c₄⁆ ∈ Γ)
    (hfpf : ∀ x ∈ S, x ^ p = 1 → ⁅⁅c₁, c₂⁆, ⁅c₃, c₄⁆⁆ * x * ⁅⁅c₁, c₂⁆, ⁅c₃, c₄⁆⁆⁻¹ = x → x = 1) :
    ∃ n : G, n ∈ Γ ∧ n ∈ Subgroup.normalizer (S : Set G) ∧
      A.map (MulAut.conj n).toMonoidHom ≠ A := by
  have hmove := exists_not_normalizes_of_doubleCommutator_fpf (p := p) (E := A) (A := A) le_rfl hA
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (fun x hx hxu => hfpf x (hAS hx) (pow_eq_one_of_card_eq_prime hA hx) hxu)
  have hn : ∀ {a b : G}, a ∈ Subgroup.normalizer (S : Set G) → b ∈ Subgroup.normalizer (S : Set G) →
      ⁅a, b⁆ ∈ Subgroup.normalizer (S : Set G) := fun {a b} ha hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  rcases hmove with h | h
  · exact ⟨⁅c₁, c₂⁆, hΓ₁, hn h₁ h₂, h⟩
  · exact ⟨⁅c₃, c₄⁆, hΓ₂, hn h₃ h₄, h⟩

theorem exists_dc2_moves_line {p : ℕ} [Fact p.Prime] {Γ S A : Subgroup G} (_hSΓ : S ≤ Γ)
    (hAS : A ≤ S) (hA : Nat.card A = p) {c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : G}
    (h₁ : c₁ ∈ Subgroup.normalizer (S : Set G)) (h₂ : c₂ ∈ Subgroup.normalizer (S : Set G))
    (h₃ : c₃ ∈ Subgroup.normalizer (S : Set G)) (h₄ : c₄ ∈ Subgroup.normalizer (S : Set G))
    (h₅ : c₅ ∈ Subgroup.normalizer (S : Set G)) (h₆ : c₆ ∈ Subgroup.normalizer (S : Set G))
    (h₇ : c₇ ∈ Subgroup.normalizer (S : Set G)) (h₈ : c₈ ∈ Subgroup.normalizer (S : Set G))
    (hΓ₁ : ⁅c₁, c₂⁆ ∈ Γ) (hΓ₂ : ⁅c₃, c₄⁆ ∈ Γ) (hΓ₃ : ⁅c₅, c₆⁆ ∈ Γ) (hΓ₄ : ⁅c₇, c₈⁆ ∈ Γ)
    (hfpf : ∀ x ∈ S, x ^ p = 1 → ⁅⁅c₁, c₂⁆, ⁅c₃, c₄⁆⁆ * x * ⁅⁅c₁, c₂⁆, ⁅c₃, c₄⁆⁆⁻¹ = x →
      ⁅⁅c₅, c₆⁆, ⁅c₇, c₈⁆⁆ * x * ⁅⁅c₅, c₆⁆, ⁅c₇, c₈⁆⁆⁻¹ = x → x = 1) :
    ∃ n : G, n ∈ Γ ∧ n ∈ Subgroup.normalizer (S : Set G) ∧
      A.map (MulAut.conj n).toMonoidHom ≠ A := by
  have hn : ∀ {a b : G}, a ∈ Subgroup.normalizer (S : Set G) → b ∈ Subgroup.normalizer (S : Set G) →
      ⁅a, b⁆ ∈ Subgroup.normalizer (S : Set G) := fun {a b} ha hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  by_contra hcon
  push Not at hcon
  have hnorm : ∀ n : G, n ∈ Γ → n ∈ Subgroup.normalizer (S : Set G) →
      A.map (MulAut.conj n).toMonoidHom = A := fun n hΓ hN => hcon n hΓ hN
  have hu₁ := commutatorElement_centralizes_of_normalizes_line hA (hnorm _ hΓ₁ (hn h₁ h₂))
    (hnorm _ hΓ₂ (hn h₃ h₄))
  have hu₂ := commutatorElement_centralizes_of_normalizes_line hA (hnorm _ hΓ₃ (hn h₅ h₆))
    (hnorm _ hΓ₄ (hn h₇ h₈))
  have hbot : A = ⊥ := (Subgroup.eq_bot_iff_forall A).2 fun a ha =>
    hfpf a (hAS ha) (pow_eq_one_of_card_eq_prime hA ha) (hu₁ a ha) (hu₂ a ha)
  rw [hbot, Subgroup.card_bot] at hA
  exact (Fact.out : p.Prime).one_lt.ne hA

theorem exists_c_moves_line {p : ℕ} [Fact p.Prime] {Γ S A : Subgroup G} (hAS : A ≤ S)
    (hA : Nat.card A = p) {c₁ c₂ : G}
    (h₁ : c₁ ∈ Subgroup.normalizer (S : Set G)) (h₂ : c₂ ∈ Subgroup.normalizer (S : Set G))
    (hΓ₁ : c₁ ∈ Γ) (hΓ₂ : c₂ ∈ Γ)
    (hfpf : ∀ x ∈ S, x ^ p = 1 → ⁅c₁, c₂⁆ * x * ⁅c₁, c₂⁆⁻¹ = x → x = 1) :
    ∃ n : G, n ∈ Γ ∧ n ∈ Subgroup.normalizer (S : Set G) ∧
      A.map (MulAut.conj n).toMonoidHom ≠ A := by
  have hmove := exists_not_normalizes_of_commutator_fpf (p := p) (E := A) (A := A) le_rfl hA
    (c₁ := c₁) (c₂ := c₂)
    (fun x hx hxu => hfpf x (hAS hx) (pow_eq_one_of_card_eq_prime hA hx) hxu)
  rcases hmove with h | h
  · exact ⟨c₁, hΓ₁, h₁, h⟩
  · exact ⟨c₂, hΓ₂, h₂, h⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw
