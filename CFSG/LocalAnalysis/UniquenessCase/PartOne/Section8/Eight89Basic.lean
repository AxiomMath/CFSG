module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Eight89Defs
public import CFSG.LocalAnalysis.UniquenessCase.UCFront08Use
public import CFSG.LocalAnalysis.UniquenessCase.UCFront78Nar

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

open CFSG.Open Subgroup
open CFSG.RankThree.PartOne (IsStronglyPEmbedded)
open CFSG.LocalAnalysis.RankThreeUC (uniqueSet normalizer_le_of_mem_uniqueSet mem_uniqueSet_of_le)
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F08

theorem r869MN_of_r869 {G : Type} [Group G] [Finite G] (D : Data G) (h : R869 D) :
    R869M D ∧ R869N D :=
  ⟨R869M_of_R869 D h, R869N_of_R869 D h⟩

theorem isProdOfCalC_of_mem {G : Type} [Group G] [Finite G] {M L : Subgroup G} (h : L ∈ calC M) :
    IsProdOfCalC M L :=
  ⟨1, fun _ => L, fun _ => h, by ext x; simp [Set.mem_mul]⟩

theorem r889_K889_le_left {G : Type} [Group G] [Finite G] (L : Subgroup G) (ω : G) :
    K889 L ω ≤ L :=
  (Subgroup.map_subtype_le _).trans inf_le_left

theorem r889_K889_le_centralizer {G : Type} [Group G] [Finite G] (L : Subgroup G) (ω : G) :
    K889 L ω ≤ centralizer ({ω} : Set G) :=
  (Subgroup.map_subtype_le _).trans inf_le_right

theorem r889_le_M {G : Type} [Group G] [Finite G] {D : Data G} {L P : Subgroup G}
    (hS : Set880 D L P) : L ≤ D.M :=
  CFSG.Quasithin.A3.subnormal_le hS.mem.1

theorem r889_mem_uniqueSet_of_isSubnormal {G : Type} [Group G] [Finite G] {M X Y : Subgroup G}
    (hM : rankThreeIsMaxTwoLocal M) (hX : X ∈ uniqueSet M) (h : IsSubnormal X Y) :
    Y ∈ uniqueSet M := by
  revert hX
  induction h with
  | refl H => exact fun hX => hX
  | step hHK hN _ ih =>
    intro hX
    have hKN := (Subgroup.normal_subgroupOf_iff_le_normalizer hHK).1 hN
    have hKM := hKN.trans (normalizer_le_of_mem_uniqueSet hM hX)
    exact ih (mem_uniqueSet_of_le hX hHK hKM)

theorem r889_normalizer_le_of_le_normalizer {G : Type} [Group G] [Finite G] {M X Y : Subgroup G}
    (hM : rankThreeIsMaxTwoLocal M) (hX : X ∈ uniqueSet M) (hXY : X ≤ Y)
    (hY : Y ≤ normalizer (X : Set G)) : normalizer (Y : Set G) ≤ M :=
  normalizer_le_of_mem_uniqueSet hM
    (r889_mem_uniqueSet_of_isSubnormal hM hX
      (IsSubnormal.step hXY ((Subgroup.normal_subgroupOf_iff_le_normalizer hXY).2 hY)
        (IsSubnormal.refl Y)))

theorem r889_normalizes_of_inputs {G : Type} [Group G] [Finite G]
    {D : Data G} (h882 : R882 D) (h885 : R885 D) {L P : Subgroup G} (hS : Set880 D L P) :
    D.M ≤ normalizer (L : Set G) :=
  (h882 L P hS).resolve_right fun h => r887_not_threeCover_of_isSpor_J2 (h885 L P hS).1 h.1

theorem r889_not_thin_of_r881 {G : Type} [Group G] [Finite G] {D : Data G} (h881 : R881 D)
    {L P : Subgroup G} (hS : Set880 D L P) : ¬ Thin8 L := by
  intro h
  have h1 := h 3 Nat.prime_three (by norm_num)
  have h2 := h881 L P hS
  omega

theorem r889_centralizer_le_of_five {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (hsp : IsStronglyPEmbedded 5 M) {f : G} (hfM : f ∈ M) (hf : orderOf f = 5) :
    centralizer ({f} : Set G) ≤ M := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine hsp.centralizer_le ?_ ?_ hfM
  · intro h1
    rw [h1, orderOf_one] at hf
    omega
  · rw [← hf]
    exact pow_orderOf_eq_one f

theorem r889_isTwoLocal_normalizer {G : Type} [Group G] {U : Subgroup G} (hU : U ≠ ⊥)
    (hUp : IsPGroup 2 U) : IsTwoLocal (normalizer (U : Set G)) :=
  ⟨U, hU, hUp, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
