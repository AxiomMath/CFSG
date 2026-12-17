module

public import CFSG.Quasithin.H13.A6Inputs13_3
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeThree
public import CFSG.CharacterTheory.Burnside
public import CFSG.Quasithin.Background.F8G2
public import CFSG.Quasithin.H13.A5F91

public section

namespace CFSG.Quasithin.H13.A5

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin CFSG.Quasithin.A5Model
open scoped Pointwise commutatorElement

section Conj

variable {G : Type} [Group G]

theorem conjClosure_le_of_two [Finite G] {T H K X : Subgroup G} (hT : IsSylowTwoOf T H)
    (hTX : T ≤ X) (hKH : K ≤ H) (hKX : K ≤ X)
    (hK : (K.subgroupOf H).Normal ∨ (conjSubgroupsBy H K).ncard = 2) :
    conjClosure K H ≤ X := by
  rcases hK with hn | h2
  · refine conjClosure_le fun h hh k hk => hKX ?_
    have := hn.conj_mem ⟨k, hKH hk⟩ (Subgroup.mem_subgroupOf.mpr hk) ⟨h, hh⟩
    exact Subgroup.mem_subgroupOf.mp this
  · obtain ⟨t, htT, htN⟩ := exists_not_mem_normalizer_of_ncard_two hT h2
    set K₁ := K.map (MulAut.conj t).toMonoidHom with hK₁
    have hne : K ≠ K₁ := fun h => htN (Subgroup.mem_normalizer_iff_map_conj_eq.mpr h.symm)
    have hsub : ({K, K₁} : Set (Subgroup G)) ⊆ conjSubgroupsBy H K := by
      intro X' hX'
      rcases hX' with rfl | rfl
      · exact ⟨1, H.one_mem, by ext x; simp⟩
      · exact ⟨t, hT.1 htT, rfl⟩
    have hfin : (conjSubgroupsBy H K).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have heq : ({K, K₁} : Set (Subgroup G)) = conjSubgroupsBy H K :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h2, Set.ncard_pair hne]) hfin
    have hK₁X : K₁ ≤ X := by
      rintro _ ⟨k, hk, rfl⟩
      exact X.mul_mem (X.mul_mem (hTX htT) (hKX hk)) (X.inv_mem (hTX htT))
    refine conjClosure_le fun h hh k hk => ?_
    have hmem : K.map (MulAut.conj h).toMonoidHom ∈ conjSubgroupsBy H K := ⟨h, hh, rfl⟩
    rw [← heq] at hmem
    have hk' : h * k * h⁻¹ ∈ K.map (MulAut.conj h).toMonoidHom := ⟨k, hk, rfl⟩
    rcases hmem with h' | h'
    · rw [h'] at hk'
      exact hKX hk'
    · rw [h'] at hk'
      exact hK₁X hk'

theorem isSolvable_of_isTwoThreeGroup [Finite G] {Y : Subgroup G} (hY : A6.IsTwoThreeGroup Y) :
    Group.IsSolvable ↥Y := by
  have : Fintype ↥Y := Fintype.ofFinite _
  have hn0 : Nat.card Y ≠ 0 := Nat.card_pos.ne'
  have hfac : Nat.card Y =
      2 ^ (Nat.card Y).factorization 2 * 3 ^ (Nat.card Y).factorization 3 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod_of_support_subset _ (s := {2, 3}) ?_ _ (fun _ _ => pow_zero _)]
    · rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    · intro p hp
      rw [Nat.support_factorization] at hp
      rcases hY p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) with
        rfl | rfl <;> simp
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow
    (a := (Nat.card Y).factorization 2) (b := (Nat.card Y).factorization 3) Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card]; exact hfac)

end Conj

namespace Setting

variable {G : Type} [Group G] [Finite G] {T L V : Subgroup G} (S : Setting G T L V)
include S

theorem lemma_13_6_26_one (h1338 : A6.Stmt13_3_8) (h37 : Vol2Native.A37ForSQTKCat)
    (h38 : Vol2Native.A38ForSQTKCat) {H : Subgroup G} (hH : H ∈ S.Hz) {K : Subgroup G}
    (hK : K ∈ cComp H) : ¬ K ≤ Subgroup.normalizer (L : Set G) := by
  intro hKM
  have hTH : T ≤ H := le_sup_right.trans hH.1.1
  have hO2 : pCoreOf 2 H ≠ ⊥ := hH.1.2
  have hHM : ¬ H ≤ Subgroup.normalizer (L : Set G) := hH.2.2
  have hTsyl : IsSylowTwoOf T H := isSylowTwoOf_of_le S.h13.sylow hTH
  have hKH : K ≤ H := le_of_mem_cComp hK
  have : IsSimpleGroup G := S.h13.simple
  have hloc : LocalSQTK G := (qtkeCore_of_cat S.h13.nonabelian S.h13.qtke).1
  have h121' : (K.subgroupOf H).Normal ∨ (conjSubgroupsBy H K).ncard = 2 := by
    rcases Vol2Native.lemma_1_2_1_three hloc h37 h38 hO2 hK with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hYM : conjClosure K H ≤ Subgroup.normalizer (L : Set G) :=
    conjClosure_le_of_two hTsyl S.T_le_NL hKH hKM h121'
  have hYH : conjClosure K H ≤ H := conjClosure_le fun h hh k hk =>
    H.mul_mem (H.mul_mem hh (hKH hk)) (H.inv_mem hh)
  have hYperf : ⁅conjClosure K H, conjClosure K H⁆ = conjClosure K H :=
    L827X.LBCaseBGlue2.conjClosure_commutator_glue2 (perfect_of_mem_cComp hK)
  have hYO2 : oTwoRes (conjClosure K H) = conjClosure K H := by
    rw [oTwoRes_eq_oTwoUpper]
    exact oTwoUpper_eq_of_perfect' hYperf
  obtain ⟨-, h23⟩ := h1338 G T L L H (conjClosure K H) S.h13 S.h13.faithful ⟨hTH, hO2⟩ hHM hYO2
    hYH (le_normalizer_conjClosure K H) hYM
  have hsolv := isSolvable_of_isTwoThreeGroup h23
  have hKY : K ≤ conjClosure K H := le_conjClosure K H
  exact not_isSolvable_of_mem_cComp hK
    (Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hKY)
      (Subgroup.inclusion_injective hKY))

end Setting

end CFSG.Quasithin.H13.A5
