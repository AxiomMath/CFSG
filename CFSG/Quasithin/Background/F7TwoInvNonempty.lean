module

public import CFSG.Quasithin.Background.F7TwoInvBasic
import CFSG.GroupTheory.BaerSuzuki
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin.F7Two

variable {Γ : Type*} [Group Γ] {L : Subgroup Γ} {a : Γ}

theorem eq_bot_or_eq_of_normalized (hsimple : IsSimpleGroup ↥L) {X : Subgroup Γ} (hXL : X ≤ L)
    (hX : ∀ l ∈ L, ∀ x ∈ X, l * x * l⁻¹ ∈ X) : X = ⊥ ∨ X = L := by
  have := hsimple
  have : (X.subgroupOf L).Normal := ⟨fun n hn g => hX g g.2 n hn⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (X.subgroupOf L) with h | h
  · left
    have hd : Disjoint X L := Subgroup.subgroupOf_eq_bot.mp h
    rw [disjoint_iff, inf_eq_left.mpr hXL] at hd
    exact hd
  · right
    exact le_antisymm hXL (Subgroup.subgroupOf_eq_top.mp h)

theorem commutative_of_isPGroup_of_simple {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hsimple : IsSimpleGroup G) (hG : IsPGroup p G) (x y : G) : x * y = y * x := by
  have := hsimple
  have : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · exact absurd h (Subgroup.nontrivial_iff_ne_bot _ |>.mp inferInstance)
  · have hx : x ∈ Subgroup.center G := by rw [h]; exact Subgroup.mem_top x
    exact (Subgroup.mem_center_iff.mp hx y).symm

theorem invXi_nonempty [Finite Γ] (hsimple : IsSimpleGroup ↥L)
    (hnonab : ∃ x y : ↥L, x * y ≠ y * x) (ha2 : a * a = 1)
    (haL : ∀ x ∈ L, a * x * a⁻¹ ∈ L) (hac : ∃ x ∈ L, a * x ≠ x * a) :
    (invXi L a).Nonempty := by
  by_contra hempty
  have h2 : ∀ x ∈ L, ∃ n : ℕ, (a * x * a⁻¹ * x⁻¹) ^ 2 ^ n = 1 := by
    intro x hx
    by_contra hcon
    exact hempty ⟨x, mem_invXi_iff.mpr ⟨hx, fun n hn => hcon ⟨n, hn⟩⟩⟩
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  set H : Subgroup Γ := L ⊔ Subgroup.zpowers a with hH
  have haH : a ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers a)
  have hLH : L ≤ H := le_sup_left
  have hHN : ∀ g ∈ H, ∀ l ∈ L, g * l * g⁻¹ ∈ L := by
    intro g hg l hl
    obtain ⟨l₀, hl₀, hg' | hg'⟩ := (mem_sup_zpowers_invol ha2 haL).mp hg
    · rw [hg']
      exact L.mul_mem (L.mul_mem hl₀ hl) (L.inv_mem hl₀)
    · have e : l₀ * a * l * (l₀ * a)⁻¹ = l₀ * (a * l * a⁻¹) * l₀⁻¹ := by group
      rw [hg', e]
      exact L.mul_mem (L.mul_mem hl₀ (haL l hl)) (L.inv_mem hl₀)
  have hconj : ∀ g ∈ H, ∃ l ∈ L, g * a * g⁻¹ = l * a * l⁻¹ := by
    intro g hg
    obtain ⟨l₀, hl₀, hg' | hg'⟩ := (mem_sup_zpowers_invol ha2 haL).mp hg
    · exact ⟨l₀, hl₀, by rw [hg']⟩
    · exact ⟨l₀, hl₀, by rw [hg']; group⟩
  have hBS : (⟨a, haH⟩ : ↥H) ∈ CFSG.pCore 2 ↥H := by
    rw [CFSG.BaerSuzuki.baer_suzuki_iff]
    intro g
    obtain ⟨l, hl, hg⟩ := hconj g g.2
    obtain ⟨n, hn⟩ := h2 l hl
    have htt : (⟨a, haH⟩ : ↥H) * ⟨a, haH⟩ = 1 := Subtype.ext ha2
    have hss : g * ⟨a, haH⟩ * g⁻¹ * (g * ⟨a, haH⟩ * g⁻¹) = 1 := by
      calc g * ⟨a, haH⟩ * g⁻¹ * (g * ⟨a, haH⟩ * g⁻¹)
          = g * (⟨a, haH⟩ * ⟨a, haH⟩) * g⁻¹ := by group
        _ = 1 := by rw [htt]; group
    refine isPGroup_closure_pair_involutions htt hss (k := n) (Subtype.ext ?_)
    have hs : ((g * ⟨a, haH⟩ * g⁻¹ : ↥H) : Γ) = l * a * l⁻¹ := hg
    have e : a * (l * a * l⁻¹) = a * l * a⁻¹ * l⁻¹ := by rw [hai]; group
    simp only [Subgroup.coe_pow, Subgroup.coe_mul, hs, e, hn, Subgroup.coe_one]
  have hQn : (CFSG.pCore 2 ↥H).Normal := CFSG.BaerSuzuki.Helpers.pCore_normal 2
  have hQp : IsPGroup 2 ↥(CFSG.pCore 2 ↥H) := CFSG.BaerSuzuki.Helpers.pCore_isPGroup 2
  set Q : Subgroup Γ := (CFSG.pCore 2 ↥H).map H.subtype with hQ
  have hQ2 : IsPGroup 2 ↥Q := hQp.map H.subtype
  have haQ : a ∈ Q := ⟨⟨a, haH⟩, hBS, rfl⟩
  have hQnorm : ∀ g ∈ H, ∀ q ∈ Q, g * q * g⁻¹ ∈ Q := by
    rintro g hg _ ⟨q, hq, rfl⟩
    exact ⟨⟨g, hg⟩ * q * ⟨g, hg⟩⁻¹, hQn.conj_mem q hq ⟨g, hg⟩, rfl⟩
  have hXnorm : ∀ l ∈ L, ∀ x ∈ Q ⊓ L, l * x * l⁻¹ ∈ Q ⊓ L := fun l hl x hx =>
    ⟨hQnorm l (hLH hl) x hx.1, L.mul_mem (L.mul_mem hl hx.2) (L.inv_mem hl)⟩
  rcases eq_bot_or_eq_of_normalized hsimple inf_le_right hXnorm with hX | hX
  · obtain ⟨x, hxL, hx⟩ := hac
    refine hx ?_
    have hxa : x * a * x⁻¹ ∈ Q := hQnorm x (hLH hxL) a haQ
    have hc : a * x * a⁻¹ * x⁻¹ ∈ Q ⊓ L := by
      refine ⟨?_, comm_mem_of_mem haL hxL⟩
      have e : a * x * a⁻¹ * x⁻¹ = a * (x * a * x⁻¹)⁻¹ := by group
      rw [e]
      exact Q.mul_mem haQ (Q.inv_mem hxa)
    rw [hX, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc
    exact hc
  · have hLQ : L ≤ Q := by
      rw [← hX]
      exact inf_le_left
    obtain ⟨x, y, hxy⟩ := hnonab
    exact hxy (commutative_of_isPGroup_of_simple hsimple (hQ2.to_le hLQ) x y)

end CFSG.Quasithin.F7Two
