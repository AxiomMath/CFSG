module

import Lean
public import CFSG.LocalAnalysis.StandardType.GGSecFivePhanPrimDefs
public import CFSG.ClassicalInvolution.Phan.Blocks

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.Blueprint CFSG.LieType.Universal CFSG.ClassicalInvolution.Phan
  CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits Matrix

open scoped MatrixGroups

@[expose] def ggSuPairBlock (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
    (a b : Fin n) : Subgroup (Su K p f n) where
  carrier := {A | ∀ i j : Fin n, ((i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) →
    (((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) i j = (1 : Matrix (Fin n) (Fin n) K) i j}
  mul_mem' := by
    intro A B hA hB i j hij
    have hAB : (((A * B : Su K p f n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
      rfl
    rw [hAB, Matrix.mul_apply]
    rcases hij with hi | hj
    · rw [Finset.sum_eq_single i]
      · rw [hA i i (Or.inl hi)]
        rw [Matrix.one_apply_eq, one_mul]
        exact hB i j (Or.inl hi)
      · intro k _ hk
        rw [hA i k (Or.inl hi), Matrix.one_apply_ne (Ne.symm hk), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single j]
      · rw [hB j j (Or.inr hj), Matrix.one_apply_eq, mul_one]
        exact hA i j (Or.inr hj)
      · intro k _ hk
        rw [hB k j (Or.inr hj), Matrix.one_apply_ne hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
  one_mem' := by
    intro i j _
    rfl
  inv_mem' := by
    intro A hA i j hij
    have hinv : (((A⁻¹ : Su K p f n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        conjTr (unitaryInvolution K p f) ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      have h1 : conjTr (unitaryInvolution K p f) ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := A.2.2
      have h2 := Matrix.inv_eq_left_inv h1
      have h3 : (((A⁻¹ : Su K p f n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))⁻¹ := Matrix.coe_units_inv _
      rw [h3, h2]
    rw [hinv]
    have hji : (j ≠ a ∧ j ≠ b) ∨ (i ≠ a ∧ i ≠ b) := hij.symm
    have hA' := hA j i hji
    simp only [conjTr, Matrix.transpose_apply, Matrix.map_apply]
    rw [hA']
    by_cases h : j = i
    · subst h
      rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne h, map_zero, Matrix.one_apply_ne (Ne.symm h)]

@[expose] def GGTableBPosSU (p : ℕ) {G : Type} [Group G] (Bs X : Subgroup G) (K : Type) [Field K] [Finite K]
    [CharP K 2] (f n : ℕ) (ψ : Su K 2 f n →* G) : Prop :=
  ∃ ε : Equiv.Perm (Fin n) ≃* ↥(ggAutomizer X Bs),
    (∀ a b : Fin n, a ≠ b →
      GGIsReflection p ((ε (Equiv.swap a b) : ↥(ggAutomizer X Bs)) : MulAut ↥Bs)) ∧
    (∀ a b : Fin n, a ≠ b →
      ggRankOneIn X Bs ((ε (Equiv.swap a b) : ↥(ggAutomizer X Bs)) : MulAut ↥Bs) =
        (ggSuPairBlock K 2 f n a b).map ψ)

@[expose] def GGSecFiveNSKGPosAInput :
    Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G)
    (𝒦 : Finset (Subgroup G)), GGSecFiveRouteCfg p B Bs x L D J 𝒦 → ¬ GGSplitLie p L →
      ∀ (ι : Type) (M : CoxeterMatrix ι) (e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)),
        GGCoxeterPres p (ggAutomizerJoin L Bs 𝒦) M e →
        (∃ (m : ℕ) (σ : Fin m ≃ ι), 5 ≤ m ∧ M = (CoxeterMatrix.A m).reindex σ) →
        (∀ r ∈ ggAutomizer L Bs, r ∈ ggCoxRefl M e → Nat.card (ggRankOneIn L Bs r) ≠ 6) →
        ∀ X : Subgroup G, (X = L ∨ X ∈ 𝒦) → ¬ GGSplitLie p X →
          ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2) (f n : ℕ) (ψ : Su K 2 f n →* G),
            Nat.card K = (2 ^ f) ^ 2 ∧ 4 ≤ n ∧ ψ.ker ≤ Subgroup.center (Su K 2 f n) ∧ ψ.range = X ∧
              p ∣ 2 ^ f + 1 ∧ GGTableBPosSU p Bs X K f n ψ ∧
              ∃ b : ℕ, n = b + 1 ∧ GGHasLabel ⟨.twA, b, f⟩ (↥X ⧸ Subgroup.center ↥X)

@[expose] def GGSecFiveRk1PhanAInput :
    Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G)
    (𝒦 : Finset (Subgroup G)), GGSecFiveRouteCfg p B Bs x L D J 𝒦 → ¬ GGSplitLie p L →
      ∀ (ι : Type) (M : CoxeterMatrix ι) (e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)),
        GGCoxeterPres p (ggAutomizerJoin L Bs 𝒦) M e → (∃ (m : ℕ) (σ : Fin m ≃ ι), 5 ≤ m ∧ M = (CoxeterMatrix.A m).reindex σ) →
        (∀ r ∈ ggAutomizer L Bs, r ∈ ggCoxRefl M e → Nat.card (ggRankOneIn L Bs r) ≠ 6) →
        ∀ X : Subgroup G, (X = L ∨ X ∈ 𝒦) →
          ∀ r ∈ ggAutomizer X Bs, r ∈ ggCoxRefl M e →
            ∃ (F : Type) (_ : Field F) (_ : Finite F)
              (θ : Matrix.SpecialLinearGroup (Fin 2) F →* G), CharP F 2 ∧
              Function.Injective θ ∧ θ.range = ggRankOneIn X Bs r ∧
              (∃ n ∈ ggRankOneIn X Bs r, n ∈ Subgroup.normalizer (Bs : Set G) ∧
                ∀ b : ↥Bs, ((r b : ↥Bs) : G) = n * b * n⁻¹) ∧
              (GGSplitLie p X → p ∣ Nat.card F - 1) ∧
              (¬ GGSplitLie p X → p ∣ Nat.card F + 1) ∧
              ∀ lab : LargeEvenLabel, LargeEvenInLambda2 lab →
                GGHasLabel lab (↥X ⧸ Subgroup.center ↥X) → 2 ^ lab.n ≤ Nat.card F

end CFSG.StandardType

end

namespace CFSG.StandardType

public lemma ggPhanNSAPairAux_suPairBlock_congr {K : Type} [Field K] [Finite K] {p f n : ℕ}
    [Fact p.Prime] [CharP K p] {a b c d : Fin n}
    (h : ({a, b} : Finset (Fin n)) = {c, d}) :
    ggSuPairBlock K p f n a b = ggSuPairBlock K p f n c d := by
  have hiff : ∀ i : Fin n, (i ≠ a ∧ i ≠ b) ↔ (i ≠ c ∧ i ≠ d) := by
    intro i
    constructor
    · rintro ⟨hi1, hi2⟩
      have h1 : i ∉ ({a, b} : Finset (Fin n)) := by simp [hi1, hi2]
      rw [h] at h1
      simpa using h1
    · rintro ⟨hi1, hi2⟩
      have h1 : i ∉ ({c, d} : Finset (Fin n)) := by simp [hi1, hi2]
      rw [← h] at h1
      simpa using h1
  apply Subgroup.ext
  intro M
  simp only [ggSuPairBlock]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact imp_congr (or_congr (hiff i) (hiff j)) Iff.rfl

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggPhanNSAPairAux_suPairBlock_comm
    {K : Type} [Field K] [Finite K] {p f n : ℕ} [Fact p.Prime] [CharP K p]
    {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∀ A ∈ ggSuPairBlock K p f n a b, ∀ B ∈ ggSuPairBlock K p f n c d, A * B = B * A := by
  classical
  intro A hA B hB
  let P : Matrix (Fin n) (Fin n) K := ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1
  let Q : Matrix (Fin n) (Fin n) K := ((B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1
  have hP : ∀ i j : Fin n, ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b)) → P i j = 0 := by
    intro i j hij
    simp only [P, Matrix.sub_apply]
    rw [hA i j (by tauto), sub_self]
  have hQ : ∀ i j : Fin n, ¬ ((i = c ∨ i = d) ∧ (j = c ∨ j = d)) → Q i j = 0 := by
    intro i j hij
    simp only [Q, Matrix.sub_apply]
    rw [hB i j (by tauto), sub_self]
  have hPQ : P * Q = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = a ∨ k = b
    · have hkc : k ≠ c := by
        intro hkc
        rcases hk with h | h
        · exact hac (h.symm.trans hkc)
        · exact hbc (h.symm.trans hkc)
      have hkd : k ≠ d := by
        intro hkd
        rcases hk with h | h
        · exact had (h.symm.trans hkd)
        · exact hbd (h.symm.trans hkd)
      have hk' : ¬ ((k = c ∨ k = d) ∧ (j = c ∨ j = d)) := by
        rintro ⟨h1, -⟩
        exact h1.elim hkc hkd
      rw [hQ k j hk', mul_zero]
    · have hk' : ¬ ((i = a ∨ i = b) ∧ (k = a ∨ k = b)) := by
        rintro ⟨-, h2⟩
        exact hk h2
      rw [hP i k hk', zero_mul]
  have hQP : Q * P = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = c ∨ k = d
    · have hka : k ≠ a := by
        intro hka'
        rcases hk with h | h
        · exact hac (hka'.symm.trans h)
        · exact had (hka'.symm.trans h)
      have hkb : k ≠ b := by
        intro hkb'
        rcases hk with h | h
        · exact hbc (hkb'.symm.trans h)
        · exact hbd (hkb'.symm.trans h)
      have hk' : ¬ ((k = a ∨ k = b) ∧ (j = a ∨ j = b)) := by
        rintro ⟨h1, -⟩
        exact h1.elim hka hkb
      rw [hP k j hk', mul_zero]
    · have hk' : ¬ ((i = c ∨ i = d) ∧ (k = c ∨ k = d)) := by
        rintro ⟨-, h2⟩
        exact hk h2
      rw [hQ i k hk', zero_mul]
  have hAm : ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + P := by
    dsimp only [P]; abel
  have hBm : ((B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + Q := by
    dsimp only [Q]; abel
  have hkey : ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [hAm, hBm]
    have hdiff : (1 + P) * (1 + Q) - (1 + Q) * (1 + P) = P * Q - Q * P := by
      noncomm_ring
    rw [hPQ, hQP, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  apply Subtype.ext
  apply Units.ext
  exact hkey

end CFSG.StandardType
