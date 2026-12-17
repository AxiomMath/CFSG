module

public import CFSG.RankThree.PartTwo.Sec19.Item1923Defs
import CFSG.RankThree.PartTwo.Sec19.Hyp1921Basic
import CFSG.RankThree.PartTwo.KFacts.KS14Orders
import CFSG.GroupTheory.PCore.OpenTransport
public import CFSG.RankThree.PartTwo.Sec19.Item194Five
import CFSG.Shared.RankThree.PartTwo.Sec19.Item1923Defs

public section

namespace CFSG.RankThree.PartTwo.Late

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
open CFSG.RankThree.PartTwo.Sec19 (starIm IsList194 IsSmall194 IsTripleA6 IsProperParabolic
  Item194UsedWide3 Item316)

variable {G : Type} [Group G] [Finite G] {A M N L K : Subgroup G} {c : G}

private theorem step1923_four_false_alt10 {X : Type} [Group X] (hL3 : IsL3OddType X)
    (hA : Nonempty (X ≃* alternatingGroup (Fin 10))) : False := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hL3
  obtain ⟨eA⟩ := hA
  have h1 : Nat.card (projSL 3 (GaloisField 2 n)) = Nat.card X :=
    Nat.card_congr e.toEquiv.symm
  have h2 : Nat.card X = Nat.card (alternatingGroup (Fin 10)) := Nat.card_congr eA.toEquiv
  have h3 : Nat.card (alternatingGroup (Fin 10)) = 1814400 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  exact step1923_five_card_ne n hn (h1.trans (h2.trans h3))

theorem item1923_four (hkf : KFacts1923) (h : Hyp1921 G A M N L)
    (hF : Facts1922 G A M N L c) (hK : K ∈ scriptJ M N) (h2 : scriptJ M N = {K})
    (hL3 : IsL3OddType (K ⧸ CFSG.pCore 2 K)) (hcK : c ∈ K) :
    Sec18.IsMaxParabolicRankTwo (starIm K N) ∧
      (∀ m ∈ M, (∀ k ∈ K, m * k * m⁻¹ * k⁻¹ ∈ CFSG.Open.pCoreOf 2 M) → m ∈ N) := by
  obtain ⟨-, hshape⟩ := step1923_list hkf.h194 h hK
  have hcA : c ∈ A := by
    rw [hF.eq_sup]
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
  have hcN : c ∈ N := h.le_N hcA
  have hmem : QuotientGroup.mk' (CFSG.pCore 2 K) (⟨c, hcK⟩ : K) ∈ starIm K N :=
    Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hcN)
  have hord : orderOf (QuotientGroup.mk' (CFSG.pCore 2 K) (⟨c, hcK⟩ : K)) = 3 :=
    step1923_five_orderOf_mk hcK hF.orderOf_c
  have hproper : IsProperParabolic (starIm K N) := by
    rcases hshape with ⟨-, hp⟩ | ⟨hA, -⟩
    · exact hp
    · exact (step1923_four_false_alt10 hL3 hA).elim
  obtain ⟨n, hn, ⟨e⟩⟩ := hL3
  have hmax : Sec18.IsMaxParabolicRankTwo (starIm K N) :=
    ((hkf.kfl3par (K ⧸ CFSG.pCore 2 K) n hn ⟨e⟩).1 (starIm K N) hproper ⟨_, hmem, hord⟩).1
  refine ⟨hmax, fun m hm hmK => Late.Hyp1921.mem_N_of_centralizes_scriptJ h hkf.h316 hm ?_⟩
  intro K' hK'
  rw [h2, Set.mem_singleton_iff] at hK'
  rw [hK']
  exact hmK

end CFSG.RankThree.PartTwo.Late
