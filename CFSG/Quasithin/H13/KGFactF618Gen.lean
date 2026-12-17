module

public import CFSG.Quasithin.Background.A4Defs
public import CFSG.LocalAnalysis.ComponentInitial.QuasisimpleOddCenterFourGroup
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

namespace CFSG.Quasithin.H13.A5

open CFSG.Quasithin

namespace KGF618

theorem oTwoUpper_top_eq {D : Type*} [Group D] [Finite D] {N : Subgroup D}
    (hsq : ∀ x : D, x * x ∈ N) (hN : ⁅N, N⁆ = N) : oTwoUpper (⊤ : Subgroup D) = N :=
  (eq_oTwoUpper_of_pow_mem le_top (fun x _ => ⟨1, by rw [pow_one, sq]; exact hsq x⟩)
    (oTwoUpper_eq_of_perfect_F9 hN).symm).symm

@[expose] def Good (X : Type*) [Group X] : Prop :=
  CFSG.IsQuasisimple X ∧ ∀ b : ℕ, Nat.card X ≠ 60 * 2 ^ b

theorem good_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (h : Good X) : Good Y :=
  ⟨LocalCores.isQuasisimple_of_mulEquiv e h.1, fun b hb => h.2 b ((Nat.card_congr e.toEquiv).trans hb)⟩

theorem conclusion_of_good {D : Type*} [Group D] [Finite D] {N : Subgroup D}
    (hsq : ∀ x : D, x * x ∈ N) (h : Good ↥N) :
    CFSG.IsQuasisimple ↥(oTwoUpper (⊤ : Subgroup D)) ∧
      ∀ b : ℕ, Nat.card ↥(oTwoUpper (⊤ : Subgroup D)) ≠ 60 * 2 ^ b := by
  have hN : ⁅N, N⁆ = N := Subgroup.isPerfect_iff.1 h.1.1
  rw [oTwoUpper_top_eq hsq hN]
  exact h

theorem conclusion_of_good_top {D : Type*} [Group D] [Finite D] (h : Good D) :
    CFSG.IsQuasisimple ↥(oTwoUpper (⊤ : Subgroup D)) ∧
      ∀ b : ℕ, Nat.card ↥(oTwoUpper (⊤ : Subgroup D)) ≠ 60 * 2 ^ b :=
  conclusion_of_good (N := ⊤) (fun _ => Subgroup.mem_top _)
    (good_of_mulEquiv Subgroup.topEquiv.symm h)

theorem ne_sixty_mul_two_pow {n d : ℕ} (hd : d ∣ n) (h2 : Nat.Coprime d 2) (h15 : ¬ d ∣ 15)
    (b : ℕ) : n ≠ 60 * 2 ^ b := by
  rintro rfl
  apply h15
  have h' : d ∣ 15 * 2 ^ (b + 2) := by
    rw [show 15 * 2 ^ (b + 2) = 60 * 2 ^ b by rw [pow_add]; ring]
    exact hd
  exact (Nat.Coprime.dvd_mul_right (Nat.Coprime.pow_right (b + 2) h2)).1 h'

theorem good_of_isSimpleGroup {X : Type*} [Group X] [Finite X] [IsSimpleGroup X] {d : ℕ}
    (hp : ¬ (Nat.card X).Prime) (hd : d ∣ Nat.card X) (h2 : Nat.Coprime d 2)
    (h15 : ¬ d ∣ 15) : Good X :=
  ⟨LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple (RankThree.PartTwo.Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card hp),
    ne_sixty_mul_two_pow hd h2 h15⟩

end KGF618

end CFSG.Quasithin.H13.A5
