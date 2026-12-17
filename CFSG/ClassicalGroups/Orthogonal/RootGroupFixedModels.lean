module

public import CFSG.ClassicalGroups.Orthogonal.OmegaPlusFixedCard

public section

namespace CFSG.ClassicalGroups.Orthogonal

open CFSG.ClassicalGroups CFSG.ClassicalGroups.F2Fixed QuadraticMap Module
  CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem isPlus_quadPlus (m : ℕ) : IsPlus (quadPlus m K) m where
  nondeg := nondegenerate_polarBilin_quadPlus m K
  finrank_eq := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]; ring
  pairs := ⟨fun i => plusPair K i, fun i j hij => plusPair_orth hij⟩

omit [CharP K 2] in
theorem isMinus_quadMinus {m : ℕ} (hm : 1 ≤ m) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : IsMinus (quadMinus m K b c) m where
  nondeg := nondegenerate_polarBilin_quadMinus_of_finite m K hirr
  finrank_eq := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    omega
  noTS := fun U hU => by
    by_contra h
    push Not at h
    refine CFSG.GroupTheory.WeirSylow.not_isPlusType_quadMinus hm hirr ⟨U, ?_, h⟩
    rw [hU, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega

end CFSG.ClassicalGroups.Orthogonal

end

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal

public lemma bmsdm_minus_two_no_singular_pair
    (f : ℕ) (β γ : GaloisField 2 f)
    (hirr : ∀ s : GaloisField 2 f, s ^ 2 + β * s + γ ≠ 0)
    (x y : Fin (2 - 1) ⊕ Fin (2 - 1) ⊕ Fin 2 → GaloisField 2 f)
    (hx : (Spin.quadMinus 2 (GaloisField 2 f) β γ) x = 0)
    (hy : (Spin.quadMinus 2 (GaloisField 2 f) β γ) y = 0)
    (hpol : QuadraticMap.polar (Spin.quadMinus 2 (GaloisField 2 f) β γ) x y = 0) :
    ¬ LinearIndependent (GaloisField 2 f) ![x, y] := by
  intro hLI
  set T : Submodule (GaloisField 2 f)
      (Fin (2 - 1) ⊕ Fin (2 - 1) ⊕ Fin 2 → GaloisField 2 f) :=
    Submodule.span (GaloisField 2 f) ({x, y} : Set _) with hTdef
  have hrange : Set.range ![x, y] = ({x, y} : Set _) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hz
      rcases hz with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hfinT : Module.finrank (GaloisField 2 f) T = 2 := by
    rw [hTdef, ← hrange, finrank_span_eq_card hLI]
    simp
  have hsing : ∀ w ∈ T, (Spin.quadMinus 2 (GaloisField 2 f) β γ) w = 0 := by
    intro w hw
    rw [hTdef, Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    rw [QuadraticMap.map_add (Spin.quadMinus 2 (GaloisField 2 f) β γ),
      QuadraticMap.map_smul, QuadraticMap.map_smul, hx, hy,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol]
    simp
  have hminus := CFSG.ClassicalGroups.Orthogonal.isMinus_quadMinus (K := GaloisField 2 f)
    (m := 2) (b := β) (c := γ) (by norm_num) hirr
  obtain ⟨u, hu, hune⟩ := hminus.noTS T hfinT
  exact hune (hsing u hu)

end CFSG.StandardType.ClassicalPosition
