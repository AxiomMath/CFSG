module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.StronglyEmbedded.Catalog
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_13
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14

public section

noncomputable section

namespace CFSG.ClassicalModels

open Matrix CFSG.BenderSuzuki CFSG.BenderSuzuki.External

theorem projectiveSpecialLinear_two_card_of_card_four
    (K : Type*) [Field K] [Finite K] (hK : Nat.card K = 4) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) K) = 60 := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2) (by
    rw [← Nat.card_eq_fintype_card, hK]
    norm_num)
  have hcenter := huppert614_card_center_of_neg_one_eq_one (K := K) (CharTwo.neg_eq 1)
  have hcard := huppert614_card_psl_mul_center (K := K)
  rw [hK, hcenter] at hcard
  norm_num at hcard
  exact hcard

theorem projectiveSpecialLinear_two_card_of_card_five
    (K : Type*) [Field K] [Finite K] (hK : Nat.card K = 5) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) K) = 60 := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let _ : Fact (2 < 5) := ⟨by norm_num⟩
  let _ : CharP K 5 := charP_of_card_eq_prime_pow (p := 5) (f := 1) (by
    rw [← Nat.card_eq_fintype_card, hK, pow_one])
  have hcenter := huppert614_card_center_of_neg_one_ne_one (K := K)
    (CharP.neg_one_ne_one K 5)
  have hcard := huppert614_card_psl_mul_center (K := K)
  rw [hK, hcenter] at hcard
  norm_num at hcard
  omega

theorem nonempty_statedLinearModel_equiv_alternating_five
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4 ∨ Nat.card K = 5) :
    Nonempty (CFSG.Assembly.LowTwoRank.StatedProj
      (CFSG.Assembly.LowTwoRank.StatedSL 2 K) ≃* alternatingGroup (Fin 5)) := by
  have h22 : (2 : ℕ) ≠ 2 ∨ Nat.card K ≠ 2 := Or.inr (by rcases hK with h | h <;> omega)
  have h23 : (2 : ℕ) ≠ 2 ∨ Nat.card K ≠ 3 := Or.inr (by rcases hK with h | h <;> omega)
  let _ := huppert_II_6_13 (K := K) 2 le_rfl h22 h23
  have hcard : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) K) = 60 := by
    rcases hK with h | h
    · exact projectiveSpecialLinear_two_card_of_card_four K h
    · exact projectiveSpecialLinear_two_card_of_card_five K h
  obtain ⟨e⟩ := nonempty_mulEquiv_alternatingGroup_five hcard
  exact ⟨(CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 K).symm.trans e⟩

theorem statedClassicalModel_PSL_inCatalog_of_card_four_or_five
    (G : Type) [Group G] (p f : ℕ)
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel G .PSL 2 p f)
    (hq : p ^ f = 4 ∨ p ^ f = 5) : CFSG.Assembly.InCatalog G := by
  obtain ⟨K, hfield, hfinite, hKcard, ⟨e⟩⟩ := h.2
  let _ := hfield
  let _ := hfinite
  obtain ⟨e5⟩ := nonempty_statedLinearModel_equiv_alternating_five K (hKcard ▸ hq)
  exact ⟨.alternating 5 le_rfl, ⟨e.trans e5⟩⟩

end CFSG.ClassicalModels

end
end

namespace CFSG.Quasithin.A3Facts
open CFSG.Open

public theorem statedPSL_two_five_of_alt_five {X : Type} [Group X]
    (e : X ≃* alternatingGroup (Fin 5)) : StatedClassicalModel X .PSL 2 5 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hK : Nat.card (ZMod 5) = 5 := by simp
  obtain ⟨e5⟩ := CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five (ZMod 5)
    (Or.inr hK)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by decide, by decide⟩, ZMod 5, inferInstance,
    inferInstance, by simp, ⟨e.trans e5.symm⟩⟩

end CFSG.Quasithin.A3Facts

namespace CFSG.QuasithinUnique.Setup.Family
open Matrix
open CFSG.Assembly.LowTwoRank

public theorem alternating_five_of_model_five {S : Type} [Group S]
    (h : StatedClassicalModel S .PSL 2 5 1) : Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  obtain ⟨e'⟩ := CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five K
    (Or.inr (by simpa using hK))
  exact ⟨e.trans e'⟩

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.Quasithin.S153D
open CFSG.Open
open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

public theorem nonempty_SL_two_four_equiv_alt_five
    {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) K ≃* alternatingGroup (Fin 5)) := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : CharP K 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2)
    (by rw [← Nat.card_eq_fintype_card, hK]; norm_num)
  have hcenter : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    obtain ⟨r, hr, hAr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
    rw [Subgroup.mem_bot]
    have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    have hr2 : r ^ 2 = 1 := by simpa using hr
    have hr1 : r = 1 := by
      have h3 : (r - 1) ^ 2 = 0 := by linear_combination hr2 - (r - 1) * h2
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    rw [hr1, map_one] at hAr
    exact Subtype.ext hAr.symm
  obtain ⟨e⟩ :=
    CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five K (Or.inl hK)
  let e1 : Matrix.SpecialLinearGroup (Fin 2) K ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
    ((QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot).symm
  exact ⟨e1.trans ((projectiveSpecialLinearGroupEquivStatedProj 2 K).trans e)⟩

end CFSG.Quasithin.S153D

namespace CFSG.QuasithinUnique.Ch1
open CFSG.Assembly
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.QuasithinUnique

public theorem statedClassicalModel_psl_two_four_of_alternating_five
    (X : Type) [Group X]
    (h : Nonempty (X ≃* alternatingGroup (Fin 5))) : StatedClassicalModel X .PSL 2 2 2 := by
  obtain ⟨e⟩ := h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
  obtain ⟨e5⟩ := CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five
    (GaloisField 2 2) (Or.inl (by rw [hcard]; norm_num))
  exact ⟨⟨Nat.prime_two, by norm_num, le_rfl, by decide, by decide⟩, GaloisField 2 2,
    inferInstance, inferInstance, hcard, ⟨e.trans e5.symm⟩⟩

end CFSG.QuasithinUnique.Ch1
