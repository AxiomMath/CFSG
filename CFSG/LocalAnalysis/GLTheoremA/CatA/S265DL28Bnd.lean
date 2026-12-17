module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.S265FL2
public import CFSG.LocalAnalysis.GLTheoremA.CatA.S265SF2
import CFSG.LocalAnalysis.GLTheoremA.CatA.S265SF1
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.GLTheoremA.S265D

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB CFSG.Assembly
open CFSG.LocalAnalysis.GLTheoremA CFSG.LocalAnalysis.GLTheoremA.S10 CFSG.LocalAnalysis.GLTheoremA.S265

theorem s265d_l28_stated {R : Type} [Group R] (h : catalogIs R tyL28) :
    CFSG.Open.StatedClassicalModel R .PSL 2 2 3 := by
  obtain ⟨i, hi, ⟨e⟩⟩ := h
  cases i with
  | cyclic _ _ => exact hi.elim
  | alternating _ _ => exact hi.elim
  | sporadic _ => exact hi.elim
  | lie d =>
    obtain ⟨d1, hv⟩ := d
    cases d1 with
    | A r q =>
      rcases r with _ | _ | r
      · exact hi.elim
      · have hq : q.card = 8 := hi
        have hmodel := CFSG.HardMathSupport.Malle.E27Lie.statedClassicalModel_typeA' hv e
        obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 3) (by norm_num) (hq.trans (by norm_num))
        rw [h1, h2] at hmodel
        exact hmodel
      · exact hi.elim
    | _ => exact hi.elim

theorem s265d_l28_psl_model {R : Type} [Group R] (h : catalogIs R tyL28) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2 ^ 3 ∧
      Nonempty (R ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  obtain ⟨-, F, _, _, hF, ⟨e⟩⟩ := s265d_l28_stated h
  exact ⟨F, inferInstance, inferInstance, hF,
    ⟨e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 F).symm⟩⟩

variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
theorem three_dvd_card_of_l28 {K : Subgroup Ω} (hL : catalogIs (PSimple 3 K) tyL28) :
    3 ∣ Nat.card K := by
  have h1 : Nat.card (PSimple 3 K) ∣ Nat.card K :=
    Subgroup.card_dvd_of_surjective (chevQuotHom_surjective 3 K)
  rw [S265.s265f_card_l28 hL] at h1
  exact (by norm_num : 3 ∣ 504).trans h1

theorem card_B_le_of_l28 {S B T : Subgroup Ω} {x : Ω} {D K : Subgroup Ω} (h : QSNL 3 S B T x D K)
    (hL : catalogIs (PSimple 3 K) tyL28) : Nat.card B ≤ 3 ^ 4 := by
  obtain ⟨-, -, hDcard, -, -, hKcomp, -⟩ := h.cfg.std
  have hKq : CFSG.Open.IsQuasisimple ↥K := hKcomp.2.2
  have : Nontrivial (PSimple 3 K) := by
    refine Finite.one_lt_card_iff_nontrivial.1 ?_
    rw [S265.s265f_card_l28 hL]
    norm_num
  obtain ⟨θ⟩ := SF.nonempty_centerQuot_equiv_pSimple (p := 3) hKq
  obtain ⟨F, _, _, hF, ⟨ePSL⟩⟩ := s265d_l28_psl_model hL
  have : Fintype F := Fintype.ofFinite F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := charP_of_card_eq_prime_pow (p := 2) (f := 3)
    (by rw [← Nat.card_eq_fintype_card]; exact hF)
  have : NeZero ((3 : ℕ) : F) :=
    ⟨fun h3 => by have := (CharP.cast_eq_zero_iff F 2 3).1 h3; omega⟩
  obtain ⟨X, hXel, hBX, -⟩ := SF.exists_aut_nl h (θ.trans ePSL)
  have hXle : Nat.card X ≤ 3 ^ 2 := S265.s265f_psl2_aut_card_le Nat.prime_three (by norm_num) hXel
  rw [hBX, hDcard]
  calc 3 ^ 2 * Nat.card X ≤ 3 ^ 2 * 3 ^ 2 := Nat.mul_le_mul_left _ hXle
    _ = 3 ^ 4 := by norm_num

end CFSG.LocalAnalysis.GLTheoremA.S265D

end
