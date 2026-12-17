module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.AltDown
public import CFSG.Models.PGLSimple
public import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable
import CFSG.LocalAnalysis.GLTheoremA.S4.Lemma49i
public import CFSG.HardMathSupport.Solomon.Coordinator.L2FldAut3
public import CFSG.HardMathSupport.Solomon.Coordinator.L2FldFixed
public import CFSG.Quasithin.EmptyFaithful.S1422Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

private def ambQ8 : TauCeti.PrimePower := ⟨2, 3, Nat.prime_two, by norm_num⟩

private theorem amb_valid_A1_ambQ8 : (TauCeti.LieTypeIndex.A 1 ambQ8).Valid := by
  simp [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
    TauCeti.LieTypeIndex.isDuplicateRepresentative_iff, ambQ8, TauCeti.PrimePower.card_def]

private theorem amb_isChev_l2 (F : Type) [Field F] [Finite F] (hF8 : Nat.card F = 8) :
    IsChevSimple 3 (StatedProj (StatedSL 2 F)) := by
  have : Fact ambQ8.p.Prime := ⟨ambQ8.prime_p⟩
  have hv : (TauCeti.LieTypeIndex.A 1 ambQ8).Valid := amb_valid_A1_ambQ8
  have hamb : ambiguousChev 3 (TauCeti.CFSGIndex.lie ⟨.A 1 ambQ8, hv⟩) :=
    Or.inr ⟨by norm_num [ambQ8, TauCeti.PrimePower.card_def], rfl⟩
  have e : StatedProj (StatedSL 2 F) ≃* (TauCeti.CFSGIndex.lie ⟨.A 1 ambQ8, hv⟩).Group :=
    (CFSG.ClassicalModels.statedLinearModelEquivGaloisPSL F 2 2 3 (by norm_num)
      (by rw [hF8]; norm_num)).trans
      (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 ambQ8 hv).symm
  exact Or.inr ⟨TauCeti.CFSGIndex.lie ⟨.A 1 ambQ8, hv⟩, hamb, ⟨e⟩⟩

theorem downLe_one_alt {n p : ℕ} (h : (n = 5 ∧ p = 5) ∨ (n = 6 ∧ p = 3)) :
    DownLe p 1 (alternatingGroup (Fin n)) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hp : p.Prime := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hp2 : p ≠ 2 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hAmb : ambiguousChev p (TauCeti.CFSGIndex.alternating n hn) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ambiguousChev]
  have hT : IsChevSimple p (alternatingGroup (Fin n)) :=
    Or.inr ⟨TauCeti.CFSGIndex.alternating n hn, hAmb, ⟨MulEquiv.refl _⟩⟩
  intro α hα I hI
  by_cases hα1 : α = 1
  · subst hα1
    rw [rtd_fixSubgroup_one] at hI
    have : IsSimpleGroup (alternatingGroup (Fin n)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    have hnp : ¬ (Nat.card (alternatingGroup (Fin n))).Prime := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [Nat.factorial]
    obtain ⟨f⟩ := rtd_nonempty_pSimple_equiv_top hp (exists_noncomm_of_simple_not_prime hnp) hI
    exact (kLevel_congr p f).trans_le (u42_kLevel_eq_one hT).le
  · exfalso
    obtain ⟨m, hm5, hmn, -⟩ := kdAltDown_holds n p hn hp hp2 α hα hα1 I hI
    have h5 : 5 ≤ m := le_trans (le_max_left 5 p) hm5
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem downLe_one_l2_eight (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = 8) :
    DownLe 3 1 (StatedProj (StatedSL 2 F)) := by
  have hF8 : Nat.card F = 8 := by rw [Nat.card_eq_fintype_card, hF]
  intro α hα I hI
  by_cases hα1 : α = 1
  · subst hα1
    rw [rtd_fixSubgroup_one] at hI
    have : IsSimpleGroup (StatedProj (StatedSL 2 F)) :=
      CFSG.Open.StatedAPI.isSimpleGroup_statedProj_statedSL (d := 2) F le_rfl
        (Or.inr (by omega)) (Or.inr (by omega))
    have hcard : Nat.card (StatedProj (StatedSL 2 F)) = 504 := by
      rw [CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (K := F) (n := 2)
        (by norm_num), hF8]
      norm_num
    have hnc : ∃ a b : StatedProj (StatedSL 2 F), a * b ≠ b * a :=
      exists_noncomm_of_simple_not_prime (by rw [hcard]; norm_num)
    obtain ⟨f⟩ := rtd_nonempty_pSimple_equiv_top (by norm_num : Nat.Prime 3) hnc hI
    exact (kLevel_congr 3 f).trans_le (u42_kLevel_eq_one (amb_isChev_l2 F hF8)).le
  · have hsolv : Group.IsSolvable ↥(fixSubgroup α) := by
      rcases CFSG.HardMathSupport.Solomon.Coordinator.l2Aut3Classification_holds F α hα with
        h | h | ⟨σ, φ, γ, hφ, hβ⟩
      · exact absurd h hα1
      · exact h
      · obtain ⟨F₀, _, _, hcard, ⟨ψ⟩⟩ :=
          CFSG.HardMathSupport.Solomon.Coordinator.l2FieldFixed_holds F α hα hα1 σ φ γ hφ hβ
        have h8 : Nat.card F₀ ^ 3 = 2 ^ 3 := by rw [← hcard, hF8]; norm_num
        have h2 : Nat.card F₀ = 2 := Nat.pow_left_injective (n := 3) (by norm_num) h8
        have ψ' : ↥(fixSubgroup α) ≃* StatedProj (StatedSL 2 F₀) := ψ
        exact amb_isSolvable_of_card_six
          ((Nat.card_congr ψ'.toEquiv).trans (Y10GInnLin.card_statedProj_statedSL_two_of_card_eq_two h2))
    exact (CFSG.LocalAnalysis.GLTheoremA.amb_false_of_solvable_component hsolv hI).elim

private theorem amb_downLe_l2_lie (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) (hq8 : q.card = 8) :
    DownLe 3 1 (TauCeti.CFSGIndex.lie ⟨.A 1 q, hv⟩).Group := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact GaloisField.card q.p q.exponent q.exponent_pos.ne'
  let : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField q.p q.exponent) = 8 := by
    rw [← Nat.card_eq_fintype_card, hK, hq8]
  have e : StatedProj (StatedSL 2 (GaloisField q.p q.exponent)) ≃*
      (TauCeti.CFSGIndex.lie ⟨.A 1 q, hv⟩).Group :=
    (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2
      (GaloisField q.p q.exponent)).symm.trans
      (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv).symm
  exact downLe_of_mulEquiv e (downLe_one_l2_eight (GaloisField q.p q.exponent) hc)

theorem ambiguous_downLe {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hU42 : ∀ (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.twistedA 3 q).Valid),
      q.card = 2 → DownLe 3 1 (TauCeti.CFSGIndex.lie ⟨.twistedA 3 q, hv⟩).Group)
    (i : TauCeti.CFSGIndex) (hi : ambiguousChev p i) : DownLe p 1 i.Group := by
  cases i with
  | cyclic r hr => simp [ambiguousChev] at hi
  | alternating n hn =>
    simp only [ambiguousChev] at hi
    rcases hi with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩
    · exact (hp2 h).elim
    · subst h
      exact downLe_one_alt (n := 5) (p := 5) (Or.inl ⟨rfl, rfl⟩)
    · exact (hp2 h).elim
    · subst h
      exact downLe_one_alt (n := 6) (p := 3) (Or.inr ⟨rfl, rfl⟩)
    · exact (hp2 h).elim
  | lie d =>
    obtain ⟨ld, hv⟩ := d
    cases ld
    case A r q =>
      rcases r with _ | _ | r
      · simp [ambiguousChev] at hi
      · simp only [ambiguousChev] at hi
        rcases hi with ⟨-, h2⟩ | ⟨hq8, rfl⟩
        · exact (hp2 h2).elim
        · exact amb_downLe_l2_lie q hv hq8
      · simp [ambiguousChev] at hi
    case twistedA r q =>
      rcases r with _ | _ | _ | _ | r
      · simp [ambiguousChev] at hi
      · simp [ambiguousChev] at hi
      · simp only [ambiguousChev] at hi
        exact (hp2 hi.2).elim
      · simp only [ambiguousChev] at hi
        obtain ⟨hq2, rfl⟩ := hi
        exact hU42 q hv hq2
      · simp [ambiguousChev] at hi
    all_goals simp [ambiguousChev] at hi
  | sporadic s => simp [ambiguousChev] at hi

end CFSG.LocalAnalysis.GLTheoremA
