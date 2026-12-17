module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F08

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open CFSG.Blueprint (LieModel)
open CFSG.RankThree.PartOne (IsStronglyPEmbedded)
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

@[expose] def Thin8 (L : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → Open.pRank p L ≤ 1

@[expose] noncomputable def DerInf8 (X : Subgroup G) : Subgroup G :=
  (⨅ n : ℕ, Subgroup.derivedSeries ↥X n).map X.subtype

@[expose] def CentOverO2 (X L : Subgroup G) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ X ∧ ∀ l ∈ L, x * l * x⁻¹ * l⁻¹ ∈ pCoreOf 2 L}

@[expose] def IsProdOfCalC (M L : Subgroup G) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Subgroup G), (∀ i, S i ∈ calC M) ∧
    (L : Set G) = (List.ofFn fun i => (S i : Set G)).prod

@[expose] def IsSU5 (X : Type) [Group X] (f : ℕ) : Prop :=
  IsQuasisimple X ∧ IsU5 (X ⧸ Subgroup.center X) f

@[expose] def IsSU5Four (X : Type) [Group X] : Prop :=
  IsSU5 X 2 ∧ Nat.card (Subgroup.center X) = 5

@[expose] def IsA6Z3 (X : Type) [Group X] : Prop :=
  IsQuasisimple X ∧ Nat.card (Subgroup.center X) = 3 ∧ IsAlt (X ⧸ Subgroup.center X) 6

@[expose] def IsA7Z3 (X : Type) [Group X] : Prop :=
  IsQuasisimple X ∧ Nat.card (Subgroup.center X) = 3 ∧ IsAlt (X ⧸ Subgroup.center X) 7

@[expose] def IsM22Z3 (X : Type) [Group X] : Prop :=
  IsQuasisimple X ∧ Nat.card (Subgroup.center X) = 3 ∧ IsSpor (X ⧸ Subgroup.center X) .M22

@[expose] def IsMathieu (X : Type) [Group X] : Prop :=
  IsSpor X .M11 ∨ IsSpor X .M12 ∨ IsSpor X .M22 ∨ IsSpor X .M23 ∨ IsSpor X .M24

@[expose] def IsG2Der (X : Type) [Group X] (n : ℕ) : Prop :=
  (n = 1 ∧ LieModel X .PSU 3 3 1) ∨ (2 ≤ n ∧ IsG2 X n)

@[expose] def Hyp81 (M L : Subgroup G) : Prop :=
  IsSubnormal L M ∧ ⁅L, L⁆ = L ∧ 2 < Open.pRank 3 L ∧
    (IsQuasisimple (Bar2 L) ∨
      ∃ L₁ L₂ L₃ : Subgroup G, L₁ ∈ calC M ∧ L₂ ∈ calC M ∧ L₃ ∈ calC M ∧
        Open.pRank 3 L₁ = 1 ∧ Open.pRank 3 L₂ = 1 ∧ Open.pRank 3 L₃ = 1 ∧
        L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧ (L : Set G) = (L₁ : Set G) * L₂ * L₃)

@[expose] def R82 (D : Data G) : Prop :=
  ∀ L : Subgroup G, Hyp81 D.M L → IsStronglyPEmbedded 3 D.M

@[expose] def R846 (D : Data G) : Prop :=
  ∀ L ∈ calC D.M, ∀ n : ℕ, IsSU3 (Bar2 L) n →
    ∀ q : ℕ, q.Prime → 3 < q → q ∣ 2 ^ n + 1 → IsStronglyPEmbedded q D.M

@[expose] def R847 (D : Data G) : Prop :=
  ∀ Y ∈ calC D.M, ∀ X : Subgroup G, X ≤ Y → ∀ q : ℕ, q.Prime → q ≠ 2 → Nat.card X = q →
    ∀ p ∈ D.sig,
      (Thin8 Y ∨ ∃ n : ℕ, IsSU3 (Bar2 Y) n ∧ 2 ^ (2 * n) ≡ 1 [MOD q]) →
      (normalizer (X : Set G) ≤ D.M ∨
        (∃ n : ℕ, IsSU3 (Bar2 Y) n ∧ n ≡ 1 [MOD 6] ∧ D.M ≤ normalizer (Y : Set G) ∧ p = 3 ∧
          evenRank G = 3 ∧ 2 ^ n ≡ 1 [MOD q]) ∨
        (∃ ℓ f : ℕ, LieModel (Bar2 Y) .PSL 2 ℓ f ∧ p = 3 ∧
          pCoreOf 2 D.M ⊓ centralizer (X : Set G) = ⊥ ∧ evenRank G = 3 ∧
          (∃ π : ℤ, (π = 1 ∨ π = -1) ∧ ((ℓ ^ f : ℕ) : ℤ) ≡ π [ZMOD 3] ∧
            ((ℓ ^ f : ℕ) : ℤ) ≡ -π [ZMOD q]) ∧
          IsL3 ↥(Opp 3 (centralizer (X : Set G))) 2 ∧
          ∃ (A : Type) (_ : Group A), LieModel A .PSL 2 ℓ f ∧
            Nonempty (↥(genFittingFStar (Bar2 D.M)) ≃*
              A × (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)))))

@[expose] def R869 (D : Data G) : Prop :=
  ∀ L : Subgroup G,
    (L ∈ calC D.M ∨ (L ≤ D.M ∧ D.M ≤ normalizer (L : Set G) ∧ IsProdOfCalC D.M L)) →
    ∀ X : Subgroup G, X ≤ L → X ⊔ pCoreOf 2 L = L → ¬ Thin8 L → calNOf X = {D.M}

@[expose] def List880 (X : Type) [Group X] : Prop :=
  IsMathieu X ∨ IsSpor X .J2 ∨ IsSpor X .HS ∨ IsSpor X .Ru ∨ IsSpor X .J4 ∨ IsA6Z3 X ∨ IsA7Z3 X ∨
    IsM22Z3 X ∨ IsAlt X 6 ∨ IsAlt X 7 ∨ IsAlt X 8 ∨ LieModel X .PSL 5 2 1 ∨ LieModel X .PSL 3 3 1 ∨
    (∃ n : ℕ, IsSp4 X n) ∨ (∃ n : ℕ, IsG2Der X n) ∨ (∃ m : ℕ, 2 < m ∧ IsSU5 X m) ∨ IsSU5Four X

@[expose] def R880 (D : Data G) : Prop :=
  ∀ L ∈ calC D.M, List880 (Bar2 L) → ¬ IsStronglyPEmbedded 3 D.M →
    ∀ P : Subgroup G, CFSG.ABGLocalTools.IsSylowOf 3 P D.M →
      IsSpor (Bar2 L) .J2 ∧ (D.sig = {5} ∧ evenRank G = 3) ∧ P ≤ L ∧
        ¬ rankThreeGamma 1 3 P ≤ D.M ∧ (P ⊓ centralizer (P : Set G)) ∈ uniqueSet D.M ∧
        Group.IsSolvable ↥(CentOverO2 D.M L)

@[expose] def R891 (D : Data G) : Prop :=
  ∀ L ∈ calC D.M, ∀ n : ℕ, Is3D4 (Bar2 L) n → IsStronglyPEmbedded 3 D.M

@[expose] def R898 (D : Data G) : Prop :=
  ∀ L ∈ calC D.M, ∀ n : ℕ, IsSU3 (Bar2 L) n → ∀ s : ℕ, Odd s → s ∣ n →
    ∀ r : ℕ, r.Prime → r ∣ 2 ^ s - 1 → ∀ X : Subgroup G, X ≤ L → Nat.card X = r →
      normalizer (X : Set G) ≤ D.M → X ∈ uniqueSet D.M

@[expose] def R899 (D : Data G) : Prop :=
  ∀ (L : Fin 3 → Subgroup G) (n : Fin 3 → ℕ) (s r : ℕ), Function.Injective L →
    (∀ i, L i ∈ calC D.M) → (∀ i, IsSz (Bar2 (L i)) (n i) ∨ IsL2 (Bar2 (L i)) (n i)) →
    Odd s → (∀ i, s ∣ n i) → r.Prime → r ∣ 2 ^ s - 1 →
    (Set.range L = {N | ∃ m ∈ D.M, N = (L 0).map (MulAut.conj m).toMonoidHom} ∨
      ∀ i, D.M ≤ normalizer (L i : Set G)) →
    IsStronglyPEmbedded r D.M

@[expose] def Hyp8100 (D : Data G) (L : Fin 2 → Subgroup G) (n : Fin 2 → ℕ) (r p : ℕ)
    (A X : Subgroup G) : Prop :=
  (∀ i, L i ∈ calC D.M) ∧ L 0 ≠ L 1 ∧ (∀ i, IsL2 (Bar2 (L i)) (n i) ∨ IsSz (Bar2 (L i)) (n i)) ∧
    r.Prime ∧ r ∣ 2 ^ Nat.gcd (n 0) (n 1) - 1 ∧ p ∈ D.sig ∧ Nat.card A = r ∧ (A ≤ L 0 ∨ A ≤ L 1) ∧
    (X : Set G) = (L 0 : Set G) * (L 1 : Set G) ∧ D.M ≤ normalizer (X : Set G)

@[expose] def Case8100Two (D : Data G) (L : Fin 2 → Subgroup G) (n : Fin 2 → ℕ) (r p : ℕ)
    (A X : Subgroup G) : Prop :=
  (∀ i, (IsL2 (Bar2 (L i)) (n i) ∧ (2 : ℤ) ^ n i ≡ -1 [ZMOD p]) ∨
      (IsSz (Bar2 (L i)) (n i) ∧ (2 : ℤ) ^ (2 * n i) ≡ -1 [ZMOD p])) ∧
    evenRank G = 3 ∧ (5 < r → X = Opp r D.M ∧ A ∈ uniqueSet D.M)

@[expose] def Hyp8102 (D : Data G) (L P : Subgroup G) (p n : ℕ) : Prop :=
  L ∈ calC D.M ∧ ((IsU5 (Bar2 L) n ∧ n = 2) ∨ IsU4 (Bar2 L) n) ∧ ¬ IsStronglyPEmbedded 3 D.M ∧
    p ∈ D.sig ∧ CFSG.ABGLocalTools.IsSylowOf 3 P L

@[expose] def NotationA8103 (L P : Subgroup G) (p n : ℕ) (A : Subgroup G) : Prop :=
  Nat.card A = 3 ∧ A ≤ P ∧
    (IsU3 (Bar2 (DerInf8 (L ⊓ centralizer (A : Set G)))) 2 ∨
      IsL2 (Bar2 (DerInf8 (L ⊓ centralizer (A : Set G)))) n) ∧
    Open.pRank p (L ⊓ centralizer (A : Set G)) = 2

@[expose] noncomputable def KOf8103 (L B : Subgroup G) : Subgroup G :=
  DerInf8 (L ⊓ centralizer (B : Set G))

@[expose] def NotationB8103 (L P : Subgroup G) (n : ℕ) (B : Subgroup G) : Prop :=
  Nat.card B = 3 ∧ B ≤ P ∧ IsL2 (Bar2 (KOf8103 L B)) (2 * n)

@[expose] def R8103 (D : Data G) : Prop :=
  ∀ (L P : Subgroup G) (p n : ℕ), Hyp8102 D L P p n →
    Even n ∧ ((2 : ℤ) ^ n ≡ -1 [ZMOD p] ∧ evenRank G = 3) ∧
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ n + 1 → IsStronglyPEmbedded q D.M) ∧
    (∃ A : Subgroup G, NotationA8103 L P p n A) ∧ (∃ B : Subgroup G, NotationB8103 L P n B) ∧
    (∀ A : Subgroup G, NotationA8103 L P p n A → A ∈ uniqueSet D.M) ∧
    (∀ B : Subgroup G, NotationB8103 L P n B → ¬ centralizer (B : Set G) ≤ D.M) ∧
    CFSG.ABGLocalTools.IsSylowOf 3 P ⊤

@[expose] def R8106 (D : Data G) : Prop :=
  ∀ (L P : Subgroup G) (p n : ℕ), Hyp8102 D L P p n → ∀ B : Subgroup G, NotationB8103 L P n B →
    pCoreOf 2 D.M ⊓ centralizer (B : Set G) = ⊥

@[expose] def R8107 (D : Data G) : Prop :=
  ∀ L₁ ∈ calC D.M, ∀ L₂ ∈ calC D.M, L₁ ≠ L₂ → Open.pRank 3 L₁ = 1 → Open.pRank 3 L₂ = 1 →
    (Thin8 L₁ ∨ ∃ n : ℕ, IsU3 (Bar2 L₁) n) → (Thin8 L₂ ∨ ∃ n : ℕ, IsU3 (Bar2 L₂) n) →
    ∀ A₁ A₂ : Subgroup G, A₁ ≤ L₁ → Nat.card A₁ = 3 → A₂ ≤ L₂ → Nat.card A₂ = 3 →
      A₁ ∈ uniqueSet D.M ∧ A₂ ∈ uniqueSet D.M

end CFSG.LocalAnalysis.UniquenessCase.UC22.F08

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UC410
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public lemma mem_centOverO2_iff_uc410 {X L : Subgroup G} {x : G} :
    x ∈ F08.CentOverO2 X L ↔ x ∈ X ∧ ∀ l ∈ L, x * l * x⁻¹ * l⁻¹ ∈ CFSG.Open.pCoreOf 2 L := by
  let Q := CFSG.Open.pCoreOf 2 L
  have hQL : Q ≤ L := CFSG.LieType.BorelTits.pCoreOf_le 2 L
  have norm_of_pred : ∀ y : G, (y ∈ X ∧ ∀ l ∈ L, y * l * y⁻¹ * l⁻¹ ∈ Q) →
      y ∈ Subgroup.normalizer (L : Set G) := by
    intro y hy
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.map_le_iff_le_comap]
      intro l hl
      rw [Subgroup.mem_comap]
      change y * l * y⁻¹ ∈ L
      have hmem : y * l * y⁻¹ = (y * l * y⁻¹ * l⁻¹) * l := by group
      rw [hmem]
      exact L.mul_mem (hQL (hy.2 l hl)) hl
    · rw [Subgroup.card_map_of_injective (MulAut.conj y).injective]
  unfold F08.CentOverO2
  constructor
  · intro hx
    change x ∈ Subgroup.closure {y : G | y ∈ X ∧ ∀ l ∈ L, y * l * y⁻¹ * l⁻¹ ∈ Q} at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact hy
    | one => exact ⟨X.one_mem, fun l _ => by simp⟩
    | mul a b _ _ ha hb =>
      refine ⟨X.mul_mem ha.1 hb.1, fun l hl => ?_⟩
      have haQ : a ∈ Subgroup.normalizer (Q : Set G) :=
        (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L) (norm_of_pred a ha)
      have h1 : a * (b * l * b⁻¹ * l⁻¹) * a⁻¹ ∈ Q :=
        (Subgroup.mem_normalizer_iff.1 haQ (b * l * b⁻¹ * l⁻¹)).1 (hb.2 l hl)
      have h2 : a * l * a⁻¹ * l⁻¹ ∈ Q := ha.2 l hl
      have hmem := Q.mul_mem h1 h2
      convert hmem using 1
      group
    | inv a _ ha =>
      refine ⟨X.inv_mem ha.1, fun l hl => ?_⟩
      have haQ : a ∈ Subgroup.normalizer (Q : Set G) :=
        (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L) (norm_of_pred a ha)
      have hq : l * a * l⁻¹ * a⁻¹ ∈ Q := by
        rw [show l * a * l⁻¹ * a⁻¹ = (a * l * a⁻¹ * l⁻¹)⁻¹ by group]
        exact Q.inv_mem (ha.2 l hl)
      have hmem := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ haQ)
        (l * a * l⁻¹ * a⁻¹)).1 hq
      convert hmem using 1
      group
  · rintro ⟨hxX, hxL⟩
    exact Subgroup.subset_closure ⟨hxX, hxL⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UC410

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F08

public theorem k89m2_card_of_IsA6Z3 {Y : Type} [Group Y] (h : IsA6Z3 Y) : Nat.card Y = 1080 := by
  obtain ⟨-, hz, e⟩ := h
  have hq : Nat.card (Y ⧸ Subgroup.center Y) = 360 := by
    obtain ⟨e⟩ := e
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
    norm_num
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Y)
  rw [hq, hz] at hcard
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F08
open scoped commutatorElement

public theorem k891ybarqs_derInf8_le {G : Type} [Group G] [Finite G] (X : Subgroup G) :
    DerInf8 X ≤ X := by
  rw [show DerInf8 X = (CFSG.perfectResidual ↥X).map X.subtype from rfl]
  exact Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F08

public theorem k891hnorm_derInf8_le {G : Type} [Group G] (Y : Subgroup G) : DerInf8 Y ≤ Y := by
  unfold DerInf8
  exact Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open scoped Pointwise commutatorElement

public theorem list880_of_isAlt_six {X : Type} [Group X] (h : IsAlt X 6) : F08.List880 X := by
  unfold F08.List880
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open scoped Pointwise commutatorElement

public theorem list880_of_isA7Z3 {X : Type} [Group X] (h : F08.IsA7Z3 X) : F08.List880 X := by
  unfold F08.List880
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open scoped Pointwise commutatorElement

public theorem list880_of_isA6Z3 {X : Type} [Group X] (h : F08.IsA6Z3 X) : F08.List880 X := by
  unfold F08.List880
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open scoped Pointwise commutatorElement

public theorem list880_of_isAlt_seven {X : Type} [Group X] (h : IsAlt X 7) : F08.List880 X := by
  unfold F08.List880
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open scoped Pointwise commutatorElement

public theorem list880_of_isAlt_eight {X : Type} [Group X] (h : IsAlt X 8) : F08.List880 X := by
  unfold F08.List880
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem kOf8103_le (L B : Subgroup G) : F08.KOf8103 L B ≤ L := by
  unfold F08.KOf8103 F08.DerInf8
  exact (Subgroup.map_subtype_le _).trans inf_le_left

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.FourteenEight
open Subgroup
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem centOverO2_le_normalizer (X L : Subgroup G) :
    F08.CentOverO2 X L ≤ normalizer (L : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    intro l hl
    rw [Subgroup.mem_comap]
    have hmem := L.mul_mem
      (CFSG.LieType.BorelTits.pCoreOf_le 2 L ((UC410.mem_centOverO2_iff_uc410.mp hx).2 l hl)) hl
    simpa [MulAut.conj_apply, mul_assoc] using hmem
  · rw [Subgroup.card_map_of_injective (MulAut.conj x).injective]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.FourteenEight
