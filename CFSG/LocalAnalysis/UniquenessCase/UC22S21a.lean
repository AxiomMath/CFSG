module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Lie
public import CFSG.LocalAnalysis.UniquenessCase.UC22S20

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open CFSG.Blueprint (LieModel)
open scoped Pointwise

section Section21Context

variable {G : Type} [Group G] [Finite G]

abbrev Choice2011 (G : Type) [Group G] : Type := Subgroup G → Subgroup G → Prop

@[expose] def AlphaCond (T B₀ : Subgroup G) (n : ℕ) : Prop :=
  ∀ e m : ℕ, Odd m → n = 2 ^ e * m →
    oPi {p | p.Prime ∧ p ∣ 2 ^ m - 1} B₀ ≤ normalizer (T : Set G)

structure Ctx21 (D : Data G) (Ch : Choice2011 G) where
  L0 : Subgroup G
  B0 : Subgroup G
  B : Subgroup G
  n : ℕ
  hL0 : L0 ∈ calLLow D.T D.M
  hn : NParam L0 n
  hB0 : B0 ∈ calB1 D.T D.M L0
  hpi : piSet B0 = etaSet n
  hα : AlphaCond D.T B0 n
  hBM : B0 ≤ D.M
  hch : Ch L0 B0
  hB : B ∈ calB1 D.T D.M L0
  hle : B ≤ B0

@[expose] def InvertedIn (M A : Subgroup G) : Prop :=
  ∃ m ∈ M, ∀ a ∈ A, m * a * m⁻¹ = a⁻¹

@[expose] def barImage (M P : Subgroup G) : Subgroup (Bar2 M) :=
  (P.subgroupOf M).map (QuotientGroup.mk' (CFSG.pCore 2 ↥M))

@[expose] def barPreimage (M : Subgroup G) (Y : Subgroup (Bar2 M)) : Subgroup G :=
  (Y.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥M))).map M.subtype

@[expose] def oTwoEOf (M : Subgroup G) : Subgroup G :=
  barPreimage M (CFSG.layer (Bar2 M))

@[expose] def oTwoFOf (M : Subgroup G) : Subgroup G :=
  barPreimage M (CFSG.fittingSubgroup (Bar2 M))

@[expose] def centE (M : Subgroup G) : Subgroup (Bar2 M) :=
  Subgroup.centralizer (CFSG.layer (Bar2 M) : Set (Bar2 M))

@[expose] def conjSetOf (M L : Subgroup G) : Set (Subgroup G) :=
  {K | ∃ g ∈ M, K = L.map (MulAut.conj g).toMonoidHom}

@[expose] def conjClosure (M L : Subgroup G) : Subgroup G :=
  ⨆ K ∈ conjSetOf M L, K

@[expose] def IsPowTwo (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

@[expose] def LieRankTwoEven (X : Type) [Group X] (n : ℕ) : Prop :=
  IsL3 X n ∨ IsSp4 X n ∨ IsG2 X n ∨ Is3D4 X n ∨ LieModel X .twistedF4 0 2 n ∨ IsU4 X n ∨
    IsU5 X n

end Section21Context

section Section21a

variable {G : Type} [Group G] [Finite G]

@[expose] def S21_1 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ _ : Ctx21 D Ch, ∀ X : Subgroup G, (Nat.card X).Prime → Nat.card X ≠ 2 →
    Group.IsSolvable ↥(X ⊔ D.T) → (∃ A : Subgroup G, IsHallOddIn A (X ⊔ D.T) ∧ IsMulCommutative A) →
    (∀ p ∈ piSet (X ⊔ D.T), p ≠ 2 → CFSG.Open.pRank p (X ⊔ D.T) ≤ 2) →
    X ∈ uniqueSet D.M →
      calMOf (X ⊔ D.T) = {D.M} ∧ ¬ X ≤ normalizer (D.T : Set G)

@[expose] def S21_2 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ A : Subgroup G, A ≤ c.B → ¬ normalizer (A : Set G) ≤ D.M

@[expose] def S21_8 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ _ : Ctx21 D Ch, ∀ L ∈ calC D.M, ∀ n : ℕ, LieRankTwoEven (BarInf L) n →
    ¬ IsPowTwo n → ∀ r : ℕ, r.Prime → r ∣ 2 ^ n - 1 →
      (IsSp4 (Bar2 L) n ∧ (L.subgroupOf D.M).Normal ∧ ∃ t ∈ D.T, ActsNontrivOnDiagram L t) ∧
      (Odd n ∧ D.k = 1) ∧
      L = Opp r D.M ∧
      ∃ X : Subgroup G, Nat.card X = r ∧ X ≤ L ∧ X ∈ uniqueSet D.M

@[expose] def S21_12 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ L ∈ calC D.M, ∀ p : ℕ, p.Prime → p ≠ 2 → IsChev (BarInf L) p →
    IsL2Odd (Bar2 L) p ∧ ⁅CFSG.Quasithin.opResidual 3 c.B, L⁆ ≤ CFSG.Open.pCoreOf 2 L

@[expose] def S21_16 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ _ : Ctx21 D Ch, ∀ L ∈ calC D.M,
    (∃ n : ℕ, Odd n ∧ IsSp4 (Bar2 L) n) ∨ (∃ n : ℕ, IsSU3 (Bar2 L) n) ∨
    (∃ n : ℕ, IsL2 (Bar2 L) n) ∨ (∃ n : ℕ, IsSz (Bar2 L) n) ∨
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ IsL2Odd (Bar2 L) p) ∨ IsJ1 (Bar2 L)

@[expose] def S21_17 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ L ∈ calC D.M,
    L = conjClosure D.M L ∨
    ((conjSetOf D.M L).ncard = 2 ∧ ∃ n : ℕ, 2 < n ∧ (IsL2 (Bar2 L) n ∨ IsSz (Bar2 L) n)) ∨
    ((conjSetOf D.M L).ncard = 2 ∧ IsJ1 (Bar2 L) ∧ c.n = 3 ∧ conjClosure D.M L = Opp 7 D.M ∧
      CFSG.Open.evenRank G = 3 ∧ ∀ A : Subgroup G, A ≤ L → Nat.card A = 7 → A ∈ uniqueSet D.M)

end Section21a

end CFSG.LocalAnalysis.UniquenessCase.UC22

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s13_barPreimage_le (M : Subgroup G) (Y : Subgroup (Bar2 M)) : barPreimage M Y ≤ M := by
  exact Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s13_barImage_barPreimage (M : Subgroup G) (Y : Subgroup (Bar2 M)) :
    barImage M (barPreimage M Y) = Y := by
  show ((((Y.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥M))).map M.subtype).subgroupOf M).map
      (QuotientGroup.mk' (CFSG.pCore 2 ↥M))) = Y
  rw [show ((Y.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥M))).map M.subtype).subgroupOf M
      = Y.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥M)) from
        Subgroup.comap_map_eq_self_of_injective M.subtype_injective _,
    Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥M)) Y]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {L : Subgroup G}

omit [Finite G] in
public theorem mem_conjSetOf_self (M L : Subgroup G) : L ∈ conjSetOf M L :=
  ⟨1, M.one_mem, by ext x; simp⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.Campbell340.le_conjClosure_self (M L : Subgroup G) : L ≤ UC22.conjClosure M L := by
  intro z hz
  have hle : L.map (MulAut.conj (1 : G)).toMonoidHom ≤ UC22.conjClosure M L :=
    le_iSup₂_of_le (f := fun K (_ : K ∈ UC22.conjSetOf M L) => K) _ ⟨1, M.one_mem, rfl⟩ le_rfl
  exact hle ⟨z, hz, by simp⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.ABGLocalTools (IsSylowOf)

public theorem k891basic_isSylowOf_barImage_top {G : Type} [Group G] [Finite G] {L P : Subgroup G}
    (hP : IsSylowOf 3 P L) : IsSylowOf 3 (barImage L P) ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ⟩ := hP.exists_sylow_eq_subgroupOf
  have hbar : barImage L P =
      (Sylow.mapSurjective (QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥L)) Q :
        Subgroup (Bar2 L)) := by
    rw [show barImage L P =
      (P.subgroupOf L).map (QuotientGroup.mk' (CFSG.pCore 2 ↥L)) from rfl, ← hQ]
    exact (Sylow.coe_mapSurjective (f := QuotientGroup.mk' (CFSG.pCore 2 ↥L))
      (QuotientGroup.mk'_surjective _) Q).symm
  rw [hbar, CFSG.ABGLocalTools.isSylowOf_iff]
  refine ⟨le_top, (Sylow.mapSurjective (QuotientGroup.mk'_surjective
    (CFSG.pCore 2 ↥L)) Q).isPGroup, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact (Sylow.mapSurjective (QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥L)) Q).not_dvd_index

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.FourteenEight
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjClosure_eq_sup_of_conjSetOf_eq {M L K : Subgroup G} (h : conjSetOf M L = {L, K}) :
    conjClosure M L = L ⊔ K := by
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    rw [h] at hA
    rcases (by simpa using hA : A = L ∨ A = K) with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · refine sup_le ?_ ?_
    · exact le_iSup₂_of_le (f := fun A (_ : A ∈ conjSetOf M L) => A) L (by rw [h]; simp) le_rfl
    · exact le_iSup₂_of_le (f := fun A (_ : A ∈ conjSetOf M L) => A) K (by rw [h]; simp) le_rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.FourteenEight

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjClosure_eq_self_of_ncard_eq_one {M L : Subgroup G}
    (h : (conjSetOf M L).ncard = 1) : conjClosure M L = L := by
  obtain ⟨K, hK⟩ := Set.ncard_eq_one.mp h
  have hLmem : L ∈ conjSetOf M L := ⟨1, M.one_mem, by ext x; simp⟩
  have hKL : K = L := by
    have : L ∈ ({K} : Set (Subgroup G)) := hK ▸ hLmem
    have hLK : L = K := by simpa using this
    exact hLK.symm
  unfold conjClosure
  rw [hK, hKL]
  simp

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {D : Data G} {Ch : Choice2011 G}

public theorem Ctx21.B0_le_normalizer (c : Ctx21 D Ch) (hodd : Odd c.n) :
    c.B0 ≤ Subgroup.normalizer (D.T : Set G) := by
  have hα := c.hα 0 c.n hodd (by simp)
  have hle : c.B0 ≤ oPi (etaSet c.n) c.B0 := by
    refine le_iSup₂_of_le c.B0 ⟨le_rfl, ?_, c.hpi.subset⟩ le_rfl
    rw [Subgroup.subgroupOf_self]
    exact Subgroup.normal_top
  exact hle.trans (by simpa [etaSet] using hα)

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem u4x_barImage_sup {M L K : Subgroup G} (hLM : L ≤ M) (hKM : K ≤ M) :
    barImage M (L ⊔ K) = barImage M L ⊔ barImage M K := by
  simp only [barImage]
  rw [Subgroup.subgroupOf_sup hLM hKM, Subgroup.map_sup]

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.ElevenNine
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22v_conjClosure_le {M K W : Subgroup G} (hW : M ≤ normalizer (W : Set G))
    (hKW : K ≤ W) : conjClosure M K ≤ W := by
  refine iSup₂_le fun A hA => ?_
  obtain ⟨g, hg, rfl⟩ := hA
  rintro _ ⟨z, hz, rfl⟩
  have := (mem_normalizer_iff.1 (hW hg) z).1 (hKW hz)
  simpa [MulAut.conj_apply] using this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.ElevenNine

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem conjClosure_le {M L : Subgroup G} (hLM : L ≤ M) : UC22.conjClosure M L ≤ M := by
  refine iSup₂_le fun K hK => ?_
  obtain ⟨x, hx, rfl⟩ := hK
  rintro _ ⟨z, hz, rfl⟩
  simpa [MulAut.conj_apply] using M.mul_mem (M.mul_mem hx (hLM hz)) (M.inv_mem hx)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree
