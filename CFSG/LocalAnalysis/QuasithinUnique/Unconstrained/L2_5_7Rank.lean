module

public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_4Aux
public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.Elementary
public import CFSG.Quasithin.Background.B2FactorizationBridge
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace CFSG.QuasithinUnique

open CFSG.Open CFSG.Quasithin

namespace L257

variable {G : Type} [Group G] [Finite G]

theorem card_sup_zpowers {p : ℕ} (hp : p.Prime) {P₀ : Subgroup G} (hcard : Nat.card P₀ = p ^ 2)
    {y : G} (hyo : orderOf y = p) (hcomm : ∀ a ∈ P₀, a * y = y * a) (hyP : y ∉ P₀) :
    Nat.card ↥(P₀ ⊔ Subgroup.zpowers y) = p ^ 3 := by
  have hAB : ∀ a ∈ P₀, ∀ b ∈ Subgroup.zpowers y, a * b = b * a := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ((Commute.zpow_right (hcomm a ha) i).eq)
  have h := card_sup_mul_card_inf_of_comm (A := P₀) (B := Subgroup.zpowers y) hAB
  have hz : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hyo]
  have hinf : P₀ ⊓ Subgroup.zpowers y = ⊥ := by
    have hdvd : Nat.card ↥(P₀ ⊓ Subgroup.zpowers y) ∣ p := hz ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have heq : P₀ ⊓ Subgroup.zpowers y = Subgroup.zpowers y :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h1, hz])
      have hy' : y ∈ P₀ ⊓ Subgroup.zpowers y := by
        rw [heq]
        exact Subgroup.mem_zpowers y
      exact hyP hy'.1
  rw [hinf, Subgroup.card_bot, hz, hcard, mul_one] at h
  rw [h]
  ring

theorem cube_contradiction (he : CFSG.Assembly.evenRank G ≤ 2) {H : Subgroup G}
    (hH : pCoreOf 2 H ≠ ⊥) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P₀ : Subgroup G}
    (hP₀ : IsElemAbelian p P₀) (hcard : Nat.card P₀ = p ^ 2) (hP₀H : P₀ ≤ H) {y : G} (hyH : y ∈ H)
    (hyo : orderOf y = p) (hcomm : ∀ a ∈ P₀, a * y = y * a) (hyP : y ∉ P₀) : False := by
  have hy : y ^ p = 1 := by rw [← hyo]; exact pow_orderOf_eq_one y
  refine Unc25G2.false_of_isElemAbelian_card_cube he hH
    (sup_le hP₀H (Subgroup.zpowers_le.mpr hyH)) hp hp2
    (LocalAnalysis.GLTheoremA.rk2_isElemAbelian_sup_zpowers hP₀ hy hcomm) (card_sup_zpowers hp hcard hyo hcomm hyP)

end L257

end CFSG.QuasithinUnique
