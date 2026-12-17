module

public import CFSG.Assembly.LowTwoRankDefs

public section

namespace CFSG.ClassicalGroups.Symplectic

open Matrix CFSG.Assembly.LowTwoRank

variable {n : ℕ} {K : Type} [Field K]

theorem blueprintGram_eq_neg_J :
    (fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -J (Fin n) K := by
  simp [J, fromBlocks_neg]

theorem blueprintGram_iff_mem_symplecticGroup (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    Aᵀ * fromBlocks 0 1 (-1) 0 * A = fromBlocks 0 1 (-1) 0 ↔
      A ∈ symplecticGroup (Fin n) K := by
  rw [blueprintGram_eq_neg_J, SymplecticGroup.mem_iff', Matrix.mul_neg, Matrix.neg_mul, neg_inj]

theorem statedSp_eq_GLSymplectic : StatedSp n K = TauCeti.GLSymplectic (Fin n) K := by
  apply le_antisymm
  · rw [StatedSp, Subgroup.closure_le]
    intro A hA
    exact TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mpr
      ((blueprintGram_iff_mem_symplecticGroup _).mp hA)
  · intro A hA
    exact Subgroup.subset_closure ((blueprintGram_iff_mem_symplecticGroup _).mpr
      (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp hA))

private theorem scalar_mul_mul_scalar_transpose (c : K)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    Matrix.scalar (Fin n ⊕ Fin n) c * M * (Matrix.scalar (Fin n ⊕ Fin n) c)ᵀ = (c ^ 2) • M := by
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, pow_two]

theorem scalar_mem_symplecticGroup_iff (hn : 1 ≤ n) (c : K) :
    Matrix.scalar (Fin n ⊕ Fin n) c ∈ symplecticGroup (Fin n) K ↔ c ^ 2 = 1 := by
  rw [SymplecticGroup.mem_iff, scalar_mul_mul_scalar_transpose]
  have hJ : J (Fin n) K (Sum.inr ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩) = 1 := by simp [J]
  constructor
  · intro h
    have := congrFun (congrFun h (Sum.inr ⟨0, hn⟩)) (Sum.inl ⟨0, hn⟩)
    simpa [hJ] using this
  · intro h
    rw [h, one_smul]

noncomputable def upperUnipotent {B : Matrix (Fin n) (Fin n) K} (hB : Bᵀ = B) :
    TauCeti.GLSymplectic (Fin n) K :=
  ⟨TauCeti.GLSymplectic.ofSymplecticGroup (Fin n) K
    ⟨fromBlocks 1 B 0 1, SymplecticGroup.fromBlocks_upper_mem_iff.mpr hB⟩,
    TauCeti.GLSymplectic.ofSymplecticGroup_mem _ _ _⟩

noncomputable def lowerUnipotent {C : Matrix (Fin n) (Fin n) K} (hC : Cᵀ = C) :
    TauCeti.GLSymplectic (Fin n) K :=
  ⟨TauCeti.GLSymplectic.ofSymplecticGroup (Fin n) K
    ⟨fromBlocks 1 0 C 1, SymplecticGroup.fromBlocks_lower_mem_iff.mpr hC⟩,
    TauCeti.GLSymplectic.ofSymplecticGroup_mem _ _ _⟩

@[simp] theorem coe_upperUnipotent {B : Matrix (Fin n) (Fin n) K} (hB : Bᵀ = B) :
    (((upperUnipotent hB : TauCeti.GLSymplectic (Fin n) K) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks 1 B 0 1 :=
  TauCeti.GLSymplectic.coe_ofSymplecticGroup _ _ _

@[simp] theorem coe_lowerUnipotent {C : Matrix (Fin n) (Fin n) K} (hC : Cᵀ = C) :
    (((lowerUnipotent hC : TauCeti.GLSymplectic (Fin n) K) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks 1 0 C 1 :=
  TauCeti.GLSymplectic.coe_ofSymplecticGroup _ _ _

theorem eq_scalar_of_commute_unipotents (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hU : ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → G * fromBlocks 1 B 0 1 = fromBlocks 1 B 0 1 * G)
    (hL : ∀ C : Matrix (Fin n) (Fin n) K, Cᵀ = C → G * fromBlocks 1 0 C 1 = fromBlocks 1 0 C 1 * G) :
    ∃ d : K, G = Matrix.scalar (Fin n ⊕ Fin n) d := by
  classical
  rw [← fromBlocks_toBlocks G] at hU hL ⊢
  set P := G.toBlocks₁₁
  set Q := G.toBlocks₁₂
  set R := G.toBlocks₂₁
  set S := G.toBlocks₂₂
  have hU' : ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → B * R = 0 ∧ P * B = B * S := by
    intro B hB
    have h := hU B hB
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add] at h
    obtain ⟨h1, h2, -, -⟩ := Matrix.fromBlocks_inj.mp h
    refine ⟨?_, ?_⟩
    · have := congrArg (· - P) h1
      simpa using this.symm
    · have := congrArg (· - Q) h2
      simpa [add_comm] using this
  have hL' : ∀ C : Matrix (Fin n) (Fin n) K, Cᵀ = C → Q * C = 0 ∧ S * C = C * P := by
    intro C hC
    have h := hL C hC
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add] at h
    obtain ⟨h1, -, h3, -⟩ := Matrix.fromBlocks_inj.mp h
    refine ⟨?_, ?_⟩
    · have := congrArg (· - P) h1
      simpa using this
    · have := congrArg (· - R) h3
      simpa [add_comm] using this
  have hsym : ∀ i : Fin n, (Matrix.single i i (1 : K))ᵀ = Matrix.single i i 1 := by
    intro i; simp [Matrix.transpose_single]
  have hR : R = 0 := by
    ext i k
    have := congrFun (congrFun (hU' _ (hsym i)).1 i) k
    simpa [Matrix.single_mul_apply_same] using this
  have hQ : Q = 0 := by
    ext k i
    have := congrFun (congrFun (hL' _ (hsym i)).1 k) i
    simpa [Matrix.mul_single_apply_same] using this
  have hPS : P = S := by simpa using (hU' 1 Matrix.transpose_one).2
  have hdiag : ∀ i j : Fin n, i ≠ j → P i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun (hU' _ (hsym j)).2 i) j
    rw [← hPS, Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hij,
      mul_one] at h
    exact h
  have hconst : ∀ i j : Fin n, P i i = P j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have hB : (Matrix.single i j (1 : K) + Matrix.single j i 1)ᵀ =
        Matrix.single i j 1 + Matrix.single j i 1 := by
      rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
    have h := congrFun (congrFun (hU' _ hB).2 i) j
    rw [← hPS, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply,
      Matrix.mul_single_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ (fun h => hij h.symm),
      Matrix.single_mul_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hij] at h
    simpa using h
  have hscalar : ∀ i₀ : Fin n, P = Matrix.scalar (Fin n) (P i₀ i₀) := by
    intro i₀
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, hconst a i₀]
    · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab, hdiag a b hab]
  rw [hR, hQ, ← hPS]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ?_⟩
    ext a
    rcases a with a | a <;> exact a.elim0
  · obtain ⟨d, hdP⟩ : ∃ d, P = Matrix.scalar (Fin n) d := ⟨_, hscalar ⟨0, hn⟩⟩
    refine ⟨d, ?_⟩
    rw [hdP, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.fromBlocks_diagonal]
    congr 1
    ext a
    rcases a with a | a <;> rfl

theorem center_GLSymplectic_eq :
    Subgroup.center (TauCeti.GLSymplectic (Fin n) K) =
      (StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (TauCeti.GLSymplectic (Fin n) K) := by
  apply le_antisymm
  · intro g hg
    rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range]
    have hcomm : ∀ h : TauCeti.GLSymplectic (Fin n) K,
        ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
            ((h : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
          ((h : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
            ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
      intro h
      have h1 := Subgroup.mem_center_iff.mp hg h
      have h2 := congrArg (fun x : TauCeti.GLSymplectic (Fin n) K =>
        ((x : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) h1
      simpa only [Subgroup.coe_mul, Units.val_mul] using h2.symm
    obtain ⟨d, hd⟩ := eq_scalar_of_commute_unipotents _
      (fun B hB => by simpa only [coe_upperUnipotent] using hcomm (upperUnipotent hB))
      (fun C hC => by simpa only [coe_lowerUnipotent] using hcomm (lowerUnipotent hC))
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨1, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro a
      rcases a with a | a <;> exact a.elim0
    · have hdet : IsUnit (((g : GL (Fin n ⊕ Fin n) K) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).det) :=
        Matrix.isUnit_det_of_invertible _
      rw [hd, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, isUnit_pow_iff
        (Finset.card_ne_zero.mpr ⟨Sum.inl ⟨0, hn⟩, Finset.mem_univ _⟩)] at hdet
      refine ⟨hdet.unit, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro a b
      rw [Matrix.GeneralLinearGroup.coe_scalar, hd]
      rfl
  · intro g hg
    rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg
    obtain ⟨c, hc⟩ := hg
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    simp only [Subgroup.coe_mul, Units.val_mul, ← hc, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem statedScalars_subgroupOf_statedSp :
    (StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K) =
      (Subgroup.center (TauCeti.GLSymplectic (Fin n) K)).comap
        (Subgroup.inclusion (statedSp_eq_GLSymplectic (n := n) (K := K)).le) := by
  rw [center_GLSymplectic_eq]
  ext g
  simp [Subgroup.mem_subgroupOf]

end CFSG.ClassicalGroups.Symplectic

end

namespace CFSG.LocalAnalysis.GLTheoremA.S267.P3.Field
open Matrix
open CFSG.Open
variable {K : Type} [Field K]

public theorem det_of_mem_statedSp_two {A : GL (Fin 2 ⊕ Fin 2) K} (hA : A ∈ StatedSp 2 K) :
    (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K).det = 1 :=
  SymplecticGroup.det_eq_one (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp
    ((CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic (n := 2) (K := K)).le hA))

end CFSG.LocalAnalysis.GLTheoremA.S267.P3.Field

namespace CFSG.AGLEmbeddingD2.SquareSymplectic
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.AGLEmbedding
variable {n : ℕ} {F : Type} [Field F]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs273d.statedScalars_subgroupOf_sp [CharP F 2] (hn : 1 ≤ n) :
    (StatedScalars (Fin n ⊕ Fin n) F).subgroupOf (StatedSp n F) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_subgroupOf] at hx
  obtain ⟨c, hc⟩ := hx
  have hmem : (c : F) ^ 2 = 1 := by
    have h := x.2
    rw [← hc, CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic,
      TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, Matrix.GeneralLinearGroup.coe_scalar,
      CFSG.ClassicalGroups.Symplectic.scalar_mem_symplecticGroup_iff hn] at h
    exact h
  have hc1 : (c : F) = 1 := by
    have h := sub_pow_char (p := 2) (c : F) 1
    rw [hmem, one_pow, sub_self] at h
    exact sub_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h)
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [OneMemClass.coe_one, ← hc, show c = 1 from Units.ext hc1, map_one]

end CFSG.AGLEmbeddingD2.SquareSymplectic

namespace CFSG.GH74.Generic
open CFSG
open CFSG.GH74
open CFSG.Assembly.LowTwoRank
open CFSG.LinearGroups
open Matrix
open Subgroup
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem statedSp_gram {n : ℕ} (x : StatedSp n F) :
    ((x : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)ᵀ *
        fromBlocks 0 1 (-1) 0 *
        ((x : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
      fromBlocks 0 1 (-1) 0 := by
  have hx : (x : GL (Fin n ⊕ Fin n) F) ∈ TauCeti.GLSymplectic (Fin n) F := by
    rw [← CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic]
    exact x.2
  exact (CFSG.ClassicalGroups.Symplectic.blueprintGram_iff_mem_symplecticGroup _).2
    (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.1 hx)

end CFSG.GH74.Generic

namespace CFSG.ClassicalInvolution.Models.SymplecticPairs
open Matrix
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups commutatorElement
variable {K : Type} [Field K] {n : ℕ}

public theorem _root_.CFSG.ComponentClassification.OddSelector.exists_scalar_of_mem_center_statedSp {g : StatedSp n K} (hg : g ∈ Subgroup.center (StatedSp n K)) :
    ∃ c : Kˣ, (g : GL (Fin n ⊕ Fin n) K) = Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) c := by
  have hsp := CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic (n := n) (K := K)
  have hmem : (⟨(g : GL (Fin n ⊕ Fin n) K), by rw [← hsp]; exact g.2⟩ :
      TauCeti.GLSymplectic (Fin n) K) ∈ Subgroup.center (TauCeti.GLSymplectic (Fin n) K) := by
    rw [Subgroup.mem_center_iff]
    intro h
    have h' : (h : GL (Fin n ⊕ Fin n) K) ∈ StatedSp n K := by rw [hsp]; exact h.2
    have := Subgroup.mem_center_iff.1 hg ⟨h, h'⟩
    apply Subtype.ext
    have h3 := congrArg Subtype.val this
    simpa using h3
  rw [CFSG.ClassicalGroups.Symplectic.center_GLSymplectic_eq, Subgroup.mem_subgroupOf] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

end CFSG.ClassicalInvolution.Models.SymplecticPairs
