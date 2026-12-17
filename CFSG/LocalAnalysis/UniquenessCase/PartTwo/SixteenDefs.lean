module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsHyp
public import CFSG.Quasithin.Background.F918P0
public import CFSG.Sporadic.He.Setup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise

section Shapes

@[expose] def IsCyclicOrd (X : Type) [Group X] (n : ℕ) : Prop :=
  IsCyclic X ∧ Nat.card X = n

@[expose] def IsSLn (X : Type) [Group X] (n a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧ Nonempty (X ≃* ↥(StatedSL n K))

@[expose] def IsLn (X : Type) [Group X] (n a : ℕ) : Prop :=
  CFSG.Blueprint.LieModel X .PSL n 2 a

@[expose] def IsSpn (X : Type) [Group X] (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    Nonempty (X ≃* ↥(StatedSp (n / 2) K))

@[expose] def IsOmegaPlus (X : Type) [Group X] (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    Nonempty (X ≃* StatedProj (StatedOmega (StatedQuadPlus (n / 2) K)))

@[expose] def IsOmegaMinus (X : Type) [Group X] (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K) (b c : K), Nat.card K = 2 ^ a ∧
    (∀ s : K, s ^ 2 + b * s + c ≠ 0) ∧
    Nonempty (X ≃* StatedProj (StatedOmega (StatedQuadMinus (n / 2) K b c)))

@[expose] def IsSUn (X : Type) [Group X] (n a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (2 ^ a) ^ 2 ∧
    Nonempty (X ≃* ↥(StatedSU n (2 ^ a) K))

end Shapes

section Natural

variable {W : Type} [CommGroup W]

@[expose] def NatSpn (H : Subgroup (MulAut W)) (U Z : Subgroup W) (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    (FFModel.nat (StatedSp (n / 2) K)).Realizes H U Z

@[expose] def NatOmegaPlus (H : Subgroup (MulAut W)) (U Z : Subgroup W) (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    (FFModel.nat (StatedOmega (StatedQuadPlus (n / 2) K))).Realizes H U Z

@[expose] def NatOmegaMinus (H : Subgroup (MulAut W)) (U Z : Subgroup W) (n a : ℕ) : Prop :=
  Even n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K) (b c : K), Nat.card K = 2 ^ a ∧
    (∀ s : K, s ^ 2 + b * s + c ≠ 0) ∧
    (FFModel.nat (StatedOmega (StatedQuadMinus (n / 2) K b c))).Realizes H U Z

@[expose] def NatSUn (H : Subgroup (MulAut W)) (U Z : Subgroup W) (n a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (2 ^ a) ^ 2 ∧
    (FFModel.nat (StatedSU n (2 ^ a) K)).Realizes H U Z

@[expose] def NatTensor (H : Subgroup (MulAut W)) (U Z : Subgroup W) (d a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    (FFModel.tensorNat d K).Realizes H U Z

@[expose] def SumOfNat (N : Subgroup (MulAut W) → Subgroup W → Subgroup W → Prop)
    (H : Subgroup (MulAut W)) (U Z : Subgroup W) (k : ℕ) : Prop :=
  ∃ I : Fin k → Subgroup W, (∀ i, Z ≤ I i) ∧
    (∀ i, I i ⊓ (Z ⊔ ⨆ (j : Fin k) (_ : j ≠ i), I j) ≤ Z) ∧
    (Z ⊔ ⨆ i, I i) = U ∧ ∀ i, N H (I i) Z

@[expose] def InducesTransvection (t : MulAut W) (U : Subgroup W) : Prop :=
  t ∈ stabSub U ∧ rk ↥(commSub U (Subgroup.zpowers t)) = 1

end Natural


section Notation

variable {G : Type} [Group G]

@[expose] noncomputable def lBar (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (L : Subgroup G) :
    Subgroup (MulAut (Vtil V₀ V hV)) :=
  barSub V₀ V hV L

@[expose] noncomputable def lStar (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (L : Subgroup G) : Subgroup (MulAut (vStar M V₀ V hV L)) :=
  barSub (v1Sub M V₀ V hV L) V hV L

@[expose] def conjSet {A : Type*} [Group A] (K N : Subgroup A) : Set (Subgroup A) :=
  {X | ∃ n ∈ N, X = K.map (MulAut.conj n).toMonoidHom}

@[expose] def IsDirectProdOfConj {A : Type*} [Group A] (X K N : Subgroup A) : Prop :=
  (∀ Y ∈ conjSet K N, Y ≤ X) ∧ (⨆ Y ∈ conjSet K N, Y) = X ∧
    (∀ Y ∈ conjSet K N, ∀ Z ∈ conjSet K N, Y ≠ Z → ⁅Y, Z⁆ = ⊥) ∧
    ∀ Y ∈ conjSet K N, Y ⊓ (⨆ Z ∈ conjSet K N, ⨆ (_ : Z ≠ Y), Z) = ⊥

end Notation

section Lists

variable {G : Type} [Group G] [Finite G]
variable (D : Data G) (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (L : Subgroup G)

@[expose] noncomputable def Case153_1 : Prop :=
  IsOmegaMinus ↥(lBar V₀ V hV L) 6 1 ∧
    NatOmegaMinus (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 6 1 ∧
    D.sig = {3} ∧ CFSG.Open.pRank 3 D.M = 3 ∧ s15 D.M V₀ V hV L = 1 ∧ mSub V₀ ≤ 2

@[expose] noncomputable def Case153_2 : Prop :=
  ∃ (K₀ : Subgroup G) (p : ℕ), K₀ ≤ L ∧
    ((p = 5 ∧ UC22.IsAlt ↥(barSub V₀ V hV K₀) 5 ∧
        AlternatingNatural (barSub (v1Sub D.M V₀ V hV L) V hV K₀)
          (commSub ⊤ (barSub (v1Sub D.M V₀ V hV L) V hV K₀)) ⊥ 5) ∨
      (p = 7 ∧ IsL3 ↥(barSub V₀ V hV K₀) 1 ∧
        BinaryNaturalSL (barSub (v1Sub D.M V₀ V hV L) V hV K₀)
          (commSub ⊤ (barSub (v1Sub D.M V₀ V hV L) V hV K₀)) ⊥ 3 1)) ∧
    IsDirectProdOfConj (lBar V₀ V hV L) (barSub V₀ V hV K₀)
      (Mbar D.M V₀ V hV ⊓ normalizer ((lBar V₀ V hV L : Subgroup _) : Set _)) ∧
    D.sig = {p} ∧ CFSG.Open.pRank p D.M = 3 ∧
    (conjSet (barSub V₀ V hV K₀)
        (Mbar D.M V₀ V hV ⊓ normalizer ((lBar V₀ V hV L : Subgroup _) : Set _))).ncard *
      s15 D.M V₀ V hV L ≤ 2 ∧
    ((conjSet (barSub V₀ V hV K₀)
        (Mbar D.M V₀ V hV ⊓ normalizer ((lBar V₀ V hV L : Subgroup _) : Set _))).ncard *
      s15 D.M V₀ V hV L = 1 → 2 < mSub V₀)

@[expose] noncomputable def Case153_3 : Prop :=
  (∃ K₀ : Subgroup G, K₀ ≤ L ∧ IsCyclicOrd ↥(barSub V₀ V hV K₀) 3 ∧
      IsDirectProdOfConj (lBar V₀ V hV L) (barSub V₀ V hV K₀)
        (Mbar D.M V₀ V hV ⊓ normalizer ((lBar V₀ V hV L : Subgroup _) : Set _)) ∧
      AlternatingNatural (barSub V₀ V hV K₀) (commSub ⊤ (barSub V₀ V hV K₀)) ⊥ 3) ∧
    (mSub V₀ ≤ 2 ∨ rk ↥(⊤ : Subgroup (Vtil V₀ V hV)) = 2)

@[expose] noncomputable def Desc153 : Prop :=
  Case153_1 D V₀ V hV L ∨ Case153_2 D V₀ V hV L ∨ Case153_3 D V₀ V hV L


@[expose] noncomputable def Case162_1 : Prop :=
  ((∃ n : ℕ, 5 ≤ n ∧ n ≤ 8 ∧ UC22.IsAlt ↥(lBar V₀ V hV L) n ∧
        SumOfNat (fun H U Z => AlternatingNatural H U Z n)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2) ∨
      (IsL3 ↥(lBar V₀ V hV L) 1 ∧
        SumOfNat (fun H U Z => BinaryNaturalSL H U Z 3 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2)) ∧
    2 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case162_2 : Prop :=
  s15 D.M V₀ V hV L = 1 ∧
    ((∃ n : ℕ, 5 ≤ n ∧ n ≤ 11 ∧ UC22.IsAlt ↥(lBar V₀ V hV L) n ∧
        SumOfNat (fun H U Z => AlternatingNatural H U Z n)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2) ∨
      (∃ m : ℕ, 3 ≤ m ∧ m ≤ 5 ∧ IsLn ↥(lBar V₀ V hV L) m 1 ∧
        SumOfNat (fun H U Z => BinaryNaturalSL H U Z m 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2) ∨
      (IsSpn ↥(lBar V₀ V hV L) 6 1 ∧
        SumOfNat (fun H U Z => NatSpn H U Z 6 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2) ∨
      (IsOmegaMinus ↥(lBar V₀ V hV L) 6 1 ∧
        SumOfNat (fun H U Z => NatOmegaMinus H U Z 6 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2) ∨
      (IsOmegaMinus ↥(lBar V₀ V hV L) 8 1 ∧
        SumOfNat (fun H U Z => NatOmegaMinus H U Z 8 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2))

@[expose] noncomputable def Case162_3 : Prop :=
  IsCyclicOrd ↥(lBar V₀ V hV L) 5 ∧ rk ↥(wTil V₀ V hV L) = 4 ∧ 2 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case162_4 : Prop :=
  IsPOnePlusTwo 3 ↥(lBar V₀ V hV L) ∧ rk ↥(wTil V₀ V hV L) = 6 ∧ 1 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case162_5 : Prop :=
  (∃ r : ℕ, IsElemAbelianOfRank 3 r ↥(lBar V₀ V hV L) ∧ rk ↥(wTil V₀ V hV L) = 2 * (r + 1)) ∧
    1 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case162_6 : Prop :=
  IsSUn ↥(lBar V₀ V hV L) 4 1 ∧ NatSUn (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 4 1 ∧
    s15 D.M V₀ V hV L = 1 ∧ D.sig = {3} ∧ CFSG.Open.pRank 3 D.M = 3

@[expose] noncomputable def Case162_7 : Prop :=
  IsOmegaPlus ↥(lBar V₀ V hV L) 4 2 ∧
    NatOmegaPlus (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 4 2 ∧ s15 D.M V₀ V hV L = 1

@[expose] noncomputable def Case162_8 : Prop :=
  ((UC22.IsL2 ↥(lBar V₀ V hV L) 2 ∧
        BinaryNaturalSL (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2 2) ∨
      (IsOmegaMinus ↥(lBar V₀ V hV L) 4 2 ∧
        NatOmegaMinus (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 4 2)) ∧
    2 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case162_9 : Prop :=
  IsSpn ↥(lBar V₀ V hV L) 6 1 ∧ gamma15 D.M V₀ V hV L = 8 ∧ s15 D.M V₀ V hV L = 1 ∧
    D.sig = {3} ∧ CFSG.Open.pRank 3 D.M = 3

@[expose] noncomputable def Concl162 : Prop :=
  Desc153 D V₀ V hV L ∨ Case162_1 D V₀ V hV L ∨ Case162_2 D V₀ V hV L ∨ Case162_3 D V₀ V hV L ∨
    Case162_4 D V₀ V hV L ∨ Case162_5 D V₀ V hV L ∨ Case162_6 D V₀ V hV L ∨
    Case162_7 D V₀ V hV L ∨ Case162_8 D V₀ V hV L ∨ Case162_9 D V₀ V hV L


@[expose] noncomputable def Case163_1 : Prop :=
  IsL3 ↥(lBar V₀ V hV L) 1 ∧ gamma15 D.M V₀ V hV L = 8 ∧ s15 D.M V₀ V hV L = 2

@[expose] noncomputable def Case163_2 : Prop :=
  IsOmegaPlus ↥(lBar V₀ V hV L) 4 3 ∧ NatOmegaPlus (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 4 3 ∧
    s15 D.M V₀ V hV L = 1

@[expose] noncomputable def Case163_3 : Prop :=
  IsOmegaMinus ↥(lBar V₀ V hV L) 4 3 ∧ NatOmegaMinus (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 4 3 ∧
    s15 D.M V₀ V hV L = 2 ∧ D.sig ⊆ {5, 13}

@[expose] noncomputable def Case163_4 : Prop :=
  UC22.IsL2 ↥(lBar V₀ V hV L) 3 ∧
    BinaryNaturalSL (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 2 3 ∧
    (s15 D.M V₀ V hV L = 2 ∨ s15 D.M V₀ V hV L = 3)

@[expose] noncomputable def Case163_5 : Prop :=
  ((IsL3 ↥(lBar V₀ V hV L) 1 ∧
        SumOfNat (fun H U Z => BinaryNaturalSL H U Z 3 1)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 3) ∨
      (UC22.IsAlt ↥(lBar V₀ V hV L) 5 ∧
        SumOfNat (fun H U Z => AlternatingNatural H U Z 5)
          (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 3)) ∧
    s15 D.M V₀ V hV L = 2

@[expose] noncomputable def Case163_6 : Prop :=
  IsOmegaMinus ↥(lBar V₀ V hV L) 6 3 ∧ NatOmegaMinus (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 6 3 ∧
    s15 D.M V₀ V hV L = 1 ∧ D.sig = {3} ∧ CFSG.Open.pRank 3 D.M = 3

@[expose] noncomputable def Case163_7 : Prop :=
  Nonempty (↥(fstarBar D.M V₀ V hV) ≃* (Multiplicative (ZMod 7) × ↥(lBar V₀ V hV L))) ∧
    IsL3 ↥(lBar V₀ V hV L) 1 ∧
    SumOfNat (fun H U Z => BinaryNaturalSL H U Z 3 1)
      (lBar V₀ V hV L) (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 3 ∧ D.sig = {7}

@[expose] noncomputable def Case163_8 : Prop :=
  (∃ (X : Type) (_ : Group X), IsL3 X 1 ∧ Nonempty (↥(lBar V₀ V hV L) ≃* (X × X))) ∧
    NatTensor (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 3 1 ∧ s15 D.M V₀ V hV L = 1 ∧ D.sig = {7}

@[expose] noncomputable def Case163_9 : Prop :=
  IsCyclicOrd ↥(lBar V₀ V hV L) 3 ∧ rk ↥(wTil V₀ V hV L) = 6 ∧ 2 ≤ s15 D.M V₀ V hV L

@[expose] noncomputable def Case163_10 : Prop :=
  IsElemAbelianOfRank 3 2 ↥(lBar V₀ V hV L) ∧ rk ↥(wTil V₀ V hV L) = 8

@[expose] noncomputable def Case163_11 : Prop :=
  ∃ r : ℕ, IsElemAbelianOfRank 7 r ↥(lBar V₀ V hV L) ∧ rk ↥(wTil V₀ V hV L) = 3 * (r + 1)

@[expose] noncomputable def Case163_12 : Prop :=
  IsCyclicOrd ↥(lBar V₀ V hV L) 7 ∧ rk ↥(wTil V₀ V hV L) = 3 ∧ 1 < s15 D.M V₀ V hV L

@[expose] noncomputable def Concl163 : Prop :=
  Concl162 D V₀ V hV L ∨ Case163_1 D V₀ V hV L ∨ Case163_2 D V₀ V hV L ∨ Case163_3 D V₀ V hV L ∨
    Case163_4 D V₀ V hV L ∨ Case163_5 D V₀ V hV L ∨ Case163_6 D V₀ V hV L ∨
    Case163_7 D V₀ V hV L ∨ Case163_8 D V₀ V hV L ∨ Case163_9 D V₀ V hV L ∨
    Case163_10 V₀ V hV L ∨ Case163_11 V₀ V hV L ∨ Case163_12 D V₀ V hV L

@[expose] noncomputable def Case164_2 : Prop :=
  ((UC22.IsAlt ↥(lBar V₀ V hV L) 5 ∧
        SumOfNat (fun H U Z => AlternatingNatural H U Z 5)
          (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 2) ∨
      (IsL3 ↥(lBar V₀ V hV L) 1 ∧
        SumOfNat (fun H U Z => BinaryNaturalSL H U Z 3 1)
          (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 2)) ∧
    D.sig = {3} ∧ CFSG.Open.pRank 3 D.M = 3 ∧
    Nonempty (↥(fstarBar D.M V₀ V hV) ≃*
      (Multiplicative (ZMod 3) × ↥(lBar V₀ V hV L) × ↥(lBar V₀ V hV L)))

@[expose] noncomputable def Case164_3 : Prop :=
  IsL3 ↥(lBar V₀ V hV L) 1 ∧
    SumOfNat (fun H U Z => BinaryNaturalSL H U Z 3 1)
      (lBar V₀ V hV L) (wTil V₀ V hV L) ⊥ 3 ∧
    D.sig = {7} ∧ CFSG.Open.pRank 7 D.M = 3 ∧
    Nonempty (↥(fstarBar D.M V₀ V hV) ≃*
      (Multiplicative (ZMod 7) × ↥(lBar V₀ V hV L) × ↥(lBar V₀ V hV L)))

@[expose] noncomputable def Case164_4 : Prop :=
  ∃ p : ℕ, (p = 3 ∨ p = 7) ∧ IsCyclicOrd ↥(lBar V₀ V hV L) p ∧
    rk ↥(wTil V₀ V hV L) = 2 * dParam p ∧ D.sig = {p} ∧ CFSG.Open.pRank p D.M = 3 ∧
    IsElemAbelianOfRank p 3 ↥(fstarBar D.M V₀ V hV)

@[expose] noncomputable def Concl164 : Prop :=
  s15 D.M V₀ V hV L = 2 ∧
    (gamma15 D.M V₀ V hV L ≤ 3 ∨ Case164_2 D V₀ V hV L ∨ Case164_3 D V₀ V hV L ∨
      Case164_4 D V₀ V hV L)

@[expose] noncomputable def Case167_1 : Prop :=
  IsOmegaMinus ↥(lBar V₀ V hV L) 6 1 ∧
    NatOmegaMinus (lBar V₀ V hV L) (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 6 1 ∧ D.sig = {3} ∧
      CFSG.Open.pRank 3 D.M = 3

@[expose] noncomputable def Case167_2 : Prop :=
  IsL3 ↥(lBar V₀ V hV L) 1 ∧
    BinaryNaturalSL (lStar D.M V₀ V hV L) (wStar D.M V₀ V hV L) ⊥ 3 1 ∧
    s15 D.M V₀ V hV L = 2 ∧ D.sig = {7}

@[expose] noncomputable def Case167_3 : Prop :=
  IsCyclicOrd ↥(lBar V₀ V hV L) 3 ∧ rk ↥(wTil V₀ V hV L) = 2 ∧ s15 D.M V₀ V hV L = 2 ∧
    D.sig = {3}

@[expose] noncomputable def Case167_4 : Prop :=
  IsSUn ↥(lBar V₀ V hV L) 4 1 ∧
    NatSUn (lStar D.M V₀ V hV L) (⊤ : Subgroup (vStar D.M V₀ V hV L)) ⊥ 4 1 ∧ D.sig = {3}

@[expose] noncomputable def Case167_5 : Prop :=
  IsOmegaPlus ↥(lBar V₀ V hV L) 4 2 ∧
    NatOmegaPlus (lBar V₀ V hV L) (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 4 2 ∧ D.sig = {5}

@[expose] noncomputable def Case167_6 : Prop :=
  IsOmegaPlus ↥(lBar V₀ V hV L) 4 3 ∧
    NatOmegaPlus (lBar V₀ V hV L) (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 4 3 ∧ D.sig = {3}

@[expose] noncomputable def Case167_7 : Prop :=
  (∃ (X : Type) (_ : Group X), IsL3 X 1 ∧ Nonempty (↥(lBar V₀ V hV L) ≃* (X × X))) ∧
    NatTensor (lBar V₀ V hV L) (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 3 1 ∧ D.sig = {7}

@[expose] noncomputable def Case167_8 : Prop :=
  IsSpn ↥(lBar V₀ V hV L) 6 1 ∧ rk ↥(⊤ : Subgroup (vStar D.M V₀ V hV L)) = 8 ∧ D.sig = {3} ∧
    CFSG.Open.pRank 3 D.M = 3

@[expose] noncomputable def Concl167 : Prop :=
  Case167_1 D V₀ V hV L ∨ Case167_2 D V₀ V hV L ∨ Case167_3 D V₀ V hV L ∨
    Case167_4 D V₀ V hV L ∨ Case167_5 D V₀ V hV L ∨ Case167_6 D V₀ V hV L ∨
    Case167_7 D V₀ V hV L ∨ Case167_8 D V₀ V hV L

end Lists

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped Matrix
variable {W : Type} [CommGroup W] [Finite W] {U : Subgroup W} {Z : Subgroup W}

omit [Finite W] in
public theorem s16t3_stable_of_realizes {D : FFModel} {H : Subgroup (MulAut W)}
    {U Z : Subgroup W} (h : D.Realizes H U Z) : StableUnder H U := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨hπs, hZU, hker, hHU, hHZ, hsec, hkerinv, β, hβs, hβk, hβe⟩ := hπ
  exact fun x hx u hu => hHU ⟨x, hx⟩ u hu

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16t_l4_sumOfNat_congr_v1 {V : Subgroup G} (hV : IsElemAbelian 2 V)
    (L : Subgroup G) {m : ℕ} {V₀ V₁ : Subgroup G} (h : V₁ = V₀)
    (hsum : SumOfNat (fun H U Z => BinaryNaturalSL H U Z m 1) (barSub V₁ V hV L)
      (⊤ : Subgroup (Vtil V₁ V hV)) ⊥ 2) :
    SumOfNat (fun H U Z => BinaryNaturalSL H U Z m 1) (barSub V₀ V hV L)
      (⊤ : Subgroup (Vtil V₀ V hV)) ⊥ 2 := by
  subst h
  exact hsum

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.LocalAnalysis.UniquenessCase.PartTwo (IsSLn)
open scoped MatrixGroups

public theorem isSLn_range_E15 {K : Type} [Field K] [Finite K] {n : ℕ} (hK : Nat.card K = 2 ^ n)
    {H : Type} [Group H] (f : SL(2, K) →* H) (hf : Function.Injective f) :
    IsSLn ↥f.range 2 n := by
  refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
  exact ⟨(MonoidHom.ofInjective hf).symm.trans
    (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 K)⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped Pointwise commutatorElement

public theorem isSpn_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n a : ℕ}
    (h : IsSpn X n a) : IsSpn Y n a := by
  obtain ⟨hn, K, hK, hKf, hcard, ⟨e'⟩⟩ := h
  exact ⟨hn, K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5.isSUn_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n a : ℕ}
    (h : IsSUn X n a) : IsSUn Y n a := by
  obtain ⟨K, hKf, hKfin, hcard, ⟨e'⟩⟩ := h
  exact ⟨K, hKf, hKfin, hcard, ⟨e.symm.trans e'⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup

public theorem s16h_e3_l3_isPSL_of_isSLn {X : Type} [Group X] (h : IsSLn X 3 1) :
    IsPSL 3 2 1 X := by
  classical
  obtain ⟨K, hF, hfin, hcard, ⟨e⟩⟩ := h
  let : Field K := hF
  let : Finite K := hfin
  have hcardK : Nat.card K = 2 := by simpa using hcard
  have hsubsing : Subsingleton Kˣ := by
    have hlt : Nat.card Kˣ < Nat.card K := natCard_units_lt K
    rw [hcardK] at hlt
    have hle : Nat.card Kˣ ≤ 1 := by omega
    have : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card] at hle
    exact Fintype.card_le_one_iff_subsingleton.mp hle
  have hscal : StatedScalars (Fin 3) K = ⊥ := by
    rw [eq_bot_iff]
    rintro A ⟨c, -, rfl⟩
    rw [Subgroup.mem_bot]
    rw [Subsingleton.elim c 1, map_one]
  have hsub : (StatedScalars (Fin 3) K).subgroupOf (StatedSL 3 K) = ⊥ := by
    rw [hscal]; simp
  refine ⟨⟨Nat.prime_two, le_rfl, by norm_num, by decide, by decide⟩, K, hF, hfin, hcard,
    ⟨?_⟩⟩
  refine e.trans ?_
  exact ((QuotientGroup.quotientMulEquivOfEq hsub).trans
    (QuotientGroup.quotientBot (G := ↥(StatedSL 3 K)))).symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_isLn_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {n a : ℕ} (h : IsLn X n a) : IsLn Y n a :=
  CFSG.Blueprint.LieModel.of_mulEquiv e h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_Three_isOmegaPlus_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n a : ℕ}
    (h : IsOmegaPlus X n a) : IsOmegaPlus Y n a := by
  obtain ⟨hn, K, hK, hKf, hcard, ⟨e'⟩⟩ := h
  exact ⟨hn, K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_Three_isOmegaMinus_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n a : ℕ}
    (h : IsOmegaMinus X n a) : IsOmegaMinus Y n a := by
  obtain ⟨hn, K, hK, hKf, b, c, hcard, hq, ⟨e'⟩⟩ := h
  exact ⟨hn, K, hK, hKf, b, c, hcard, hq, ⟨e.symm.trans e'⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise

public theorem s16n9b_isPSL_of_isL3 {X : Type} [Group X] (h : IsL3 X 1) : IsPSL 3 2 1 X := by
  rcases h with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exact h
  all_goals exact absurd h0 (by norm_num)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
open CFSG.Quasithin
open CFSG.Open
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c167_stable_natOmegaMinus {H : Subgroup (MulAut W)} {I Z : Subgroup W} {n k : ℕ}
    (h : NatOmegaMinus H I Z n k) : StableUnder H I := by
  obtain ⟨-, K, hKf, hKfin, b, c, -, -, π, hπ⟩ := h
  exact fun x hx w hw => hπ.2.2.2.1 ⟨x, hx⟩ w hw

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped Pointwise commutatorElement

public theorem one_le_of_isOmegaMinus_four {X : Type} [Group X] {m : ℕ}
    (h : IsOmegaMinus X 4 m) : 1 ≤ m := by
  obtain ⟨-, K, hKfield, hKfinite, b, q, hKcard, -, -⟩ := h
  let : Field K := hKfield
  let : Finite K := hKfinite
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have hKgt : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [hKcard, h0, pow_zero] at hKgt
  exact lt_irrefl 1 hKgt

end CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

public theorem s16h_rk_sumOfNat_le
    {N : Subgroup (MulAut W) → Subgroup W → Subgroup W → Prop} {L : Subgroup (MulAut W)}
    {U Z : Subgroup W} {k m : ℕ} (h : SumOfNat N L U Z k)
    (hm : ∀ I : Subgroup W, N L I Z → rk ↥I = rk ↥Z + m) :
    rk ↥U ≤ rk ↥Z + k * m := by
  obtain ⟨I, hZI, hind, hsup, hnat⟩ := h
  have hfin : ∀ s : Finset (Fin k), rk ↥(Z ⊔ ⨆ i ∈ s, I i) = rk ↥Z + s.card * m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hbot : (⨆ i ∈ (∅ : Finset (Fin k)), I i) = ⊥ := by
          refine iSup_eq_bot.2 fun i => iSup_eq_bot.2 fun hi => ?_
          exact absurd hi (Finset.notMem_empty i)
        rw [hbot, sup_bot_eq]
        simp
    | insert a s has ih =>
        have hTX : (⨆ i ∈ s, I i) ≤ ⨆ (j : Fin k) (_ : j ≠ a), I j := by
          refine iSup_le fun i => iSup_le fun his => ?_
          exact le_iSup₂ (f := fun j (_ : j ≠ a) => I j) i (fun hia => has (hia ▸ his))
        have hle : Z ⊔ ⨆ i ∈ s, I i ≤ Z ⊔ ⨆ (j : Fin k) (_ : j ≠ a), I j :=
          sup_le le_sup_left (hTX.trans le_sup_right)
        have hinf : (Z ⊔ ⨆ i ∈ s, I i) ⊓ I a = Z := by
          refine le_antisymm ?_ (le_inf le_sup_left (hZI a))
          calc (Z ⊔ ⨆ i ∈ s, I i) ⊓ I a
              ≤ I a ⊓ (Z ⊔ ⨆ (j : Fin k) (_ : j ≠ a), I j) :=
                le_inf inf_le_right (inf_le_left.trans hle)
            _ ≤ Z := hind a
        have h2 := rk_sup_add_rk_inf (Z ⊔ ⨆ i ∈ s, I i) (I a)
        rw [hinf] at h2
        have h3 : rk ↥(I a) = rk ↥Z + m := hm (I a) (hnat a)
        rw [ih, h3] at h2
        have h4 : (s.card + 1) * m = s.card * m + m := by ring
        have hsup_ins : Z ⊔ ⨆ i ∈ insert a s, I i = (Z ⊔ ⨆ i ∈ s, I i) ⊔ I a := by
          rw [Finset.iSup_insert, sup_comm (I a) (⨆ i ∈ s, I i), ← sup_assoc]
        rw [hsup_ins, Finset.card_insert_of_notMem has, h4]
        omega
  have huniv : (⨆ i ∈ (Finset.univ : Finset (Fin k)), I i) = ⨆ i, I i := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => iSup_le fun _ => le_iSup (fun i => I i) i
    · exact iSup_le fun i =>
        le_iSup₂ (f := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => I i) i
          (Finset.mem_univ i)
  have h5 := hfin Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, huniv, hsup] at h5
  exact le_of_eq h5

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_T7_mem_conjSet_self {A : Type*} [Group A] (K N : Subgroup A) : K ∈ conjSet K N := by
  refine ⟨1, N.one_mem, ?_⟩
  ext x
  simp

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_eq_of_ncard_conjSet {A : Type*} [Group A] {X K N : Subgroup A}
    (hX : IsDirectProdOfConj X K N) (h1 : (conjSet K N).ncard = 1) : X = K := by
  obtain ⟨Y, hY⟩ := Set.ncard_eq_one.1 h1
  have hK : K ∈ conjSet K N := ⟨1, N.one_mem, by ext x; simp⟩
  rw [hY, Set.mem_singleton_iff] at hK
  have h2 := hX.2.1
  rw [hY, iSup_singleton] at h2
  rw [← h2, hK]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public lemma s16e_two_isIrr_iff {W : Type} [CommGroup W] (A : Subgroup (MulAut W))
    (J : Subgroup W) : IsIrrOn A J ⊥ ↔ XMod.IsIrr ↥A J := by
  unfold IsIrrOn XMod.IsIrr XMod.IsIrrSec XMod.IsInv StableUnder
  constructor
  · rintro ⟨hlt, hstab, -, hmin⟩
    exact ⟨fun a j hj => hstab a a.2 j hj, hlt,
      fun J' hJ' _ hJ'J => hmin J' (fun a ha u hu => hJ' ⟨a, ha⟩ u hu) bot_le hJ'J⟩
  · rintro ⟨hinv, hlt, hmin⟩
    exact ⟨hlt, (fun a ha u hu => hinv ⟨a, ha⟩ u hu),
      (fun a _ u hu => by rw [Subgroup.mem_bot] at hu ⊢; rw [hu, map_one]),
      fun J' hJ' _ hJ'J => hmin J' (fun a u hu => hJ' (a : MulAut W) a.2 u hu) bot_le hJ'J⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE.isSLn_of_mulEquiv_A01 {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n a : ℕ}
    (h : IsSLn X n a) : IsSLn Y n a := by
  obtain ⟨K, hKf, hKfin, hcard, ⟨e'⟩⟩ := h
  exact ⟨K, hKf, hKfin, hcard, ⟨e.symm.trans e'⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_e3_sumOfNat_map {T : Type} [CommGroup T] (x : MulAut T)
    {N : Subgroup (MulAut T) → Subgroup T → Subgroup T → Prop}
    (hN : ∀ H U, N H U ⊥ →
      N (H.map (MulAut.conj x).toMonoidHom) (U.map x.toMonoidHom) ⊥)
    {H : Subgroup (MulAut T)} {U : Subgroup T} {k : ℕ}
    (h : SumOfNat N H U ⊥ k) :
    SumOfNat N (H.map (MulAut.conj x).toMonoidHom) (U.map x.toMonoidHom) ⊥ k := by
  obtain ⟨I, -, hind, hsup, hnat⟩ := h
  refine ⟨fun i => (I i).map x.toMonoidHom, fun i => bot_le, ?_, ?_,
    fun i => hN _ _ (hnat i)⟩
  · intro i
    have hle := Subgroup.map_mono (f := x.toMonoidHom) (hind i)
    rw [Subgroup.map_inf_eq _ _ x.toMonoidHom x.injective, Subgroup.map_sup,
      Subgroup.map_bot] at hle
    simp only [Subgroup.map_iSup x.toMonoidHom] at hle
    simpa using hle
  · have h := congrArg (fun V : Subgroup T => V.map x.toMonoidHom) hsup
    rwa [Subgroup.map_sup, Subgroup.map_bot, Subgroup.map_iSup x.toMonoidHom] at h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
open Subgroup
variable {W : Type} [CommGroup W]

public theorem iSup_conjSet_eq (L Y : Subgroup (MulAut W)) :
    (⨆ X ∈ conjSet L Y, X) = ⨆ φ ∈ Y, L.map (MulAut.conj φ).toMonoidHom := by
  apply le_antisymm
  · refine iSup₂_le fun X hX => ?_
    obtain ⟨n, hn, rfl⟩ := hX
    exact le_iSup₂_of_le n hn le_rfl
  · exact iSup₂_le fun φ hφ =>
      le_iSup₂_of_le (L.map (MulAut.conj φ).toMonoidHom) ⟨φ, hφ, rfl⟩ le_rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16h_H5_sumOfNat_one {N : Subgroup (MulAut W) → Subgroup W → Subgroup W → Prop}
    {L : Subgroup (MulAut W)} {U Z : Subgroup W} (hZ : Z ≤ U) (hN : N L U Z) :
    SumOfNat N L U Z 1 := by
  refine ⟨fun _ => U, ?_, ?_, ?_, ?_⟩
  · intro i; exact hZ
  · intro i
    have hsup : (⨆ (j : Fin 1) (_ : j ≠ i), U) = ⊥ := by
      rw [iSup_eq_bot]
      intro j
      rw [iSup_eq_bot]
      intro hji
      exact (hji (Subsingleton.elim j i)).elim
    rw [hsup, sup_bot_eq]
    exact inf_le_right
  · rw [iSup_const]
    exact sup_eq_right.mpr hZ
  · intro i; exact hN

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_stableUnder_fixV {L : Subgroup (MulAut W)}
    (hL : IsElemAbelianOfRank 3 2 ↥L) (H : Subgroup (MulAut W)) (hHL : H ≤ L) :
    StableUnder L (fixV H) := by
  intro x hxL w hw
  rw [mem_fixV] at hw ⊢
  intro h hh
  have hcomm : h * x = x * h := s16h_e3_CycTwo_comm_of_rank hL (hHL hh) hxL
  calc h (x w) = (h * x) w := by rw [MulAut.mul_apply]
    _ = (x * h) w := by rw [hcomm]
    _ = x (h w) := by rw [MulAut.mul_apply]
    _ = x w := by rw [hw h hh]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_false_of_isCyclicOrd {X : Type} [Group X] [Finite X] {n : ℕ}
    (hn : n.Prime) (hQ : CFSG.Open.IsQuasisimple X) (h : IsCyclicOrd X n) : False :=
  s16c13bc_not_quasisimple_of_isPGroup hn hQ (IsPGroup.of_card (n := 1) (by rw [h.2, pow_one]))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
