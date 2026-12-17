module

public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapF4Data
public import Certificates.Certificate43
import CFSG.GroupTheory.AlternatingFive.SylowTwo
public import CFSG.CGT.Timmesfeld75.Cfg214Gen
public import CFSG.LargeExtraspecial.S9TIXC
public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPShape
public import CFSG.LocalAnalysis.WeakClosure81.SevenFour
public import CFSG.LocalAnalysis.WeakClosure81.SevenKGen
public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.Basic
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import CFSG.Shared.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms_3

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsL2)

private theorem wcgapsl_oTwoMod_bot_eq_bot {Y : Type} [Group Y] [Finite Y] (L : Subgroup Y)
    (hsimple : IsSimpleGroup ↥L) (hcard : Nat.card ↥L = 60) :
    oTwoMod (⊥ : Subgroup Y) L = ⊥ := by
  rw [oTwoMod]
  refine le_antisymm (iSup₂_le fun W hW => ?_) bot_le
  have hWL : W ≤ L := hW.2.1
  have hWnorm : (W.subgroupOf L).Normal := hW.2.2.1
  have hW2 : IsPGroup 2 W := by
    intro w
    obtain ⟨k, hk⟩ := hW.2.2.2 (w : Y) w.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have := hWnorm
  rcases hsimple.eq_bot_or_eq_top_of_normal (W.subgroupOf L) with h | h
  · rw [← Subgroup.map_subgroupOf_eq_of_le hWL, h, Subgroup.map_bot]
  · exfalso
    have hWL' : W = L := by
      have h1 : W = (⊤ : Subgroup ↥L).map L.subtype := by
        rw [← Subgroup.map_subgroupOf_eq_of_le hWL, h]
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype] at h1
      exact h1
    have hPL : IsPGroup 2 ↥L := hWL' ▸ hW2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2) (G := ↥L)).mp hPL
    rw [hcard] at hn
    have h3 : 3 ∣ 2 ^ n := by rw [← hn]; norm_num
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by norm_num)

theorem centralKData_of_subline {G : Type} [Group G] [Finite G]
    {S K : Subgroup G} (hS : IsSylowIn 2 S (⊤ : Subgroup G)) (hK : IsL2 ↥K 2)
    (hZ : Nat.card ↥(S ⊓ centralizer (S : Set G)) = 4)
    (hZK : S ⊓ centralizer (S : Set G) ≤ K)
    (hN : normalizer ((S ⊓ centralizer (S : Set G) : Subgroup G) : Set G) ≤
      normalizer (S : Set G)) :
    CentralKData S (S ⊓ centralizer (S : Set G)) := by
  classical
  set A : Subgroup G := S ⊓ centralizer (S : Set G) with hA
  have hcardK : Nat.card ↥K = 60 := wcgapsl_card_of_isL2 hK
  have hsimpleK : IsSimpleGroup ↥K := wcgapsl_isSimpleGroup_of_isL2 hK
  have hO2 : oTwoMod (⊥ : Subgroup G) K = ⊥ :=
    wcgapsl_oTwoMod_bot_eq_bot K hsimpleK hcardK
  have hshape : HasQuotShape K (oTwoMod (⊥ : Subgroup G) K : Set G)
      (fun X _ => IsL2 X 2) :=
    wcgapsl_hasQuotShape_of_oTwoMod_eq_bot hK hO2
  have hnotA : ¬ A ≤ oTwoMod (⊥ : Subgroup G) K := by
    intro hle
    rw [hO2] at hle
    have hAbot : A = ⊥ := le_antisymm hle bot_le
    have h1 : Nat.card ↥A = 1 := by rw [hAbot]; exact Subgroup.card_bot
    omega
  have hSK2 : IsPGroup 2 ↥(S ⊓ K) :=
    hS.isPGroup.of_injective (Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective inf_le_left)
  have hSK2K : IsPGroup 2 ↥((S ⊓ K).subgroupOf K) :=
    hSK2.of_equiv (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
  obtain ⟨Q, hQle⟩ := hSK2K.exists_le_sylow
  have hQcard : Nat.card ↥Q = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmult : Nat.card ↥Q = 2 ^ (Nat.card ↥K).factorization 2 :=
      Sylow.card_eq_multiplicity Q
    rw [hmult, hcardK, factorization_sixty]
    norm_num
  have hbound : Nat.card ↥(S ⊓ K) ≤ 4 := by
    calc Nat.card ↥(S ⊓ K)
        = Nat.card ↥((S ⊓ K).subgroupOf K) :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv).symm
      _ ≤ Nat.card ↥Q :=
          Finite.card_le_of_embedding
            ⟨fun x => Subgroup.inclusion hQle x, Subgroup.inclusion_injective hQle⟩
      _ = 4 := hQcard
  have hAeq : A = S ⊓ K :=
    Subgroup.eq_of_le_of_card_ge (le_inf inf_le_left hZK) (by rw [hZ]; exact hbound)
  have hSKeq : S ⊓ K = A := hAeq.symm
  have hcard_AK : Nat.card ↥(A.subgroupOf K) = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv, hZ]
  have hnd : ¬ 2 ∣ (A.subgroupOf K).index := by
    have hmul := Subgroup.card_mul_index (A.subgroupOf K)
    rw [hcard_AK, hcardK] at hmul
    have hidx : (A.subgroupOf K).index = 15 := by omega
    rw [hidx]
    norm_num
  have hPA : IsPGroup 2 ↥(A.subgroupOf K) := by rw [hAeq]; exact hSK2K
  have hsyl : IsSylowIn 2 (S ⊓ K) K := by
    refine ⟨inf_le_right, hSK2, ?_⟩
    show ¬ 2 ∣ ((S ⊓ K).subgroupOf K).index
    have hsub : (S ⊓ K).subgroupOf K = A.subgroupOf K := by rw [← hSKeq]
    rw [hsub]
    exact hnd
  have hNA : K ⊓ normalizer (S : Set G) = K ⊓ normalizer (A : Set G) := by
    refine le_antisymm ?_ ?_
    · intro g hg
      obtain ⟨hgK, hgS⟩ := Subgroup.mem_inf.mp hg
      have hgNK : g ∈ normalizer (K : Set G) := Subgroup.le_normalizer hgK
      have hgN : g ∈ normalizer ((K ⊓ S : Subgroup G) : Set G) :=
        Subgroup.inf_normalizer_le_normalizer_inf (Subgroup.mem_inf.mpr ⟨hgNK, hgS⟩)
      have hKSA : K ⊓ S = A := by rw [inf_comm]; exact hSKeq
      rw [hKSA] at hgN
      exact Subgroup.mem_inf.mpr ⟨hgK, hgN⟩
    · intro g hg
      obtain ⟨hgK, hgA⟩ := Subgroup.mem_inf.mp hg
      exact Subgroup.mem_inf.mpr ⟨hgK, hN hgA⟩
  have hidx : (K ⊓ ((⊤ : Subgroup G) ⊓ normalizer (S : Set G))).relIndex K = 5 := by
    rw [top_inf_eq, hNA]
    exact wcgapsl_relIndex_normalizer_eq_five hK hZK hPA hnd
  exact ⟨K, hZK, hnotA, hshape, hsyl, hidx⟩

end CFSG.LocalAnalysis.WeakClosure81

end
