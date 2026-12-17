module

public import CFSG.LocalAnalysis.StandardType.GGNbrTableForms
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

public theorem gnhs_lab_eq {lab : LargeEvenLabel} {t : LargeEvenLieTag} {r n : ℕ}
    (ht : lab.tag = t) (hr : lab.rank = r) (hn : lab.n = n) : lab = ⟨t, r, n⟩ := by
  obtain ⟨t', r', n'⟩ := lab
  simp_all

theorem largeEvenHalfSplit_true {p : ℕ} {lab : LargeEvenLabel} {c : Prop}
    (h : LargeEvenHalfSplit p lab c) : LargeEvenHalfSplit p lab True := by
  rcases h with h | h | h | ⟨ht, hr, hn, -, hp⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hr, hn, trivial, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem largeEvenHalfSplit_dvd {p : ℕ} {lab : LargeEvenLabel} {c : Prop}
    (hlab : LargeEvenInLambda2 lab) (h : LargeEvenHalfSplit p lab c) :
    p ∣ (2 ^ lab.n) ^ 2 - 1 ∨ (p = 7 ∧ (lab = ⟨.A, 8, 1⟩ ∨ lab = ⟨.E6, 0, 1⟩)) := by
  obtain ⟨t, r, n⟩ := lab
  rcases h with (h1 | h2 | h3 | h4) | h5 | h6 | h7 | h8 | h9
  · exact Or.inl (dvd_sq_sub_one_of_dvd h1.2)
  · exact Or.inl (dvd_sq_sub_one_of_dvd_add_one h2.2.2)
  · exact Or.inl (dvd_sq_sub_one_of_dvd h3.2)
  · refine Or.inl ?_
    rw [h4.1, h4.2]
    norm_num
  · exact Or.inl (dvd_sq_sub_one_of_dvd_add_one h5.2)
  · exact Or.inl (dvd_sq_sub_one_of_dvd h6.2)
  · refine Or.inl ?_
    rw [h7.2.2.1, h7.2.2.2.2]
    norm_num
  · refine Or.inr ⟨h8.2.2.2, Or.inl ?_⟩
    exact gnhs_lab_eq h8.1 h8.2.1 h8.2.2.1
  · obtain ⟨h9t, h9n, h9p⟩ := h9
    dsimp only at h9t
    subst h9t
    have hr : r = 0 := hlab.2
    exact Or.inr ⟨h9p, Or.inr (gnhs_lab_eq rfl hr h9n)⟩

theorem eq_of_ggLabelIso_of_exc {lab lab' : LargeEvenLabel}
    (hex : lab = ⟨.A, 8, 1⟩ ∨ lab = ⟨.E6, 0, 1⟩) (h : GGLabelIso lab' lab) : lab' = lab := by
  obtain ⟨t', r', n'⟩ := lab'
  rcases hex with rfl | rfl
  · unfold GGLabelIso at h
    rcases h with h | h | h | h | h | h | h | h <;> simp_all
  · unfold GGLabelIso at h
    rcases h with h | h | h | h | h | h | h | h <;> simp_all

end CFSG.StandardType

end

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem gctt_markedModel_twisted {lab : LargeEvenLabel} (hlab : LargeEvenInLambda2 lab)
    (h : lab.tag = .twA ∨ lab.tag = .twD) :
    LargeEvenLabelAll lab fun R _ _ _ => MarkedModel lab R := by
  intro Q hQ
  obtain ⟨t, l, n⟩ := lab
  obtain ⟨hn, hl⟩ := hlab
  dsimp only at h hn hl
  rcases h with rfl | rfl
  · obtain ⟨hl1, hl2⟩ := hl
    dsimp only [LargeEvenRawDatum, MarkedModel, markTag, markRank, markChar, markDeg] at hQ ⊢
    refine recipeUnitary_imp (fun K _ _ hK I F hq => ⟨hq, ?_⟩) hQ
    refine Or.inl ⟨by decide, statedClassicalModel_unitary (l + 1) n hK
      ⟨Nat.prime_two, hn, by omega, fun h => ?_⟩⟩
    simp only [Prod.mk.injEq] at h
    have := four_le_two_pow (hl2 (by omega))
    omega
  · dsimp only [LargeEvenRawDatum, MarkedModel, markTag, markRank, markChar, markDeg] at hQ ⊢
    split_ifs at hQ ⊢ with h2 h3
    · refine recipeLinear_imp (fun K _ _ hK I F hq => ⟨hq, ?_⟩) hQ
      have hK' : Nat.card K = 2 ^ (2 * n) := by rw [hK, ← pow_mul, mul_comm]
      have h4 := four_le_two_pow (n := 2 * n) (by omega)
      exact Or.inl ⟨by decide, statedClassicalModel_linear 2 (2 * n) hK'
        ⟨Nat.prime_two, by omega, le_rfl, fun h => by simp only [Prod.mk.injEq] at h; omega,
          fun h => by simp only [Prod.mk.injEq] at h; omega⟩⟩
    · refine recipeUnitary_imp (fun K _ _ hK I F hq => ⟨hq, ?_⟩) hQ
      exact Or.inl ⟨by decide, statedClassicalModel_unitary 4 n hK
        ⟨Nat.prime_two, hn, by omega, by simp⟩⟩
    · refine recipeOmegaMinus_imp (fun K _ _ hK b c hbc I F hq => ⟨hq, ?_⟩) hQ
      exact Or.inl ⟨by decide, statedClassicalModel_omegaMinus l n hK b c hbc
        ⟨Nat.prime_two, hn, by omega⟩⟩

end CFSG.StandardType
