module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.Matrix

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

open CFSG.Open

@[expose] def rhoOmega (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; 1, 1]

@[expose] def blockDiag3 (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      (if i.val / 2 = 0 then A₀ else if i.val / 2 = 1 then A₁ else if i.val / 2 = 2 then A₂
        else 1) ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩
    else 0

@[expose] def rhoL (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (A₀ A₁ : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F :=
  Matrix.fromBlocks A₀ A₁ A₁ (A₀ + A₁)

@[expose] def ofColumns (F : Type) [Field F] [Fintype F] [DecidableEq F] {ι : Type}
    (img : ι → ι → F) : Matrix ι ι F :=
  Matrix.of fun r k => img k r

@[expose] def bv (F : Type) [Field F] [Fintype F] [DecidableEq F] {ι : Type} [DecidableEq ι]
    (i : ι) : ι → F :=
  Pi.single i 1

@[expose] def Row8 (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  Fintype.card F = 8 → ∀ b c : F, (∀ s : F, s ^ 2 + b * s + c ≠ 0) →
    ∀ α : F, α ^ 2 + α = 1 + c / b ^ 2 →
    let e : Fin 3 → (Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F) := fun i => bv F (Sum.inl i)
    let f : Fin 3 → (Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F) := fun i => bv F (Sum.inr (Sum.inl i))
    let u : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F := bv F (Sum.inr (Sum.inr 0))
    let v : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F := bv F (Sum.inr (Sum.inr 1))
    ∀ z₀ t₀ : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) F,
    (z₀ : Matrix _ _ F) = ofColumns F (Sum.elim ![e 0 + f 1, f 0 + e 1, e 2]
      (Sum.elim ![e 1, e 0, f 2] ![α • u + b⁻¹ • v, (c / b) • u + (α + 1) • v])) →
    (t₀ : Matrix _ _ F) = ofColumns F (Sum.elim ![e 1, e 0 + e 1, e 2]
      (Sum.elim ![f 0 + f 1, f 0, f 2] ![u, v])) →
    MatrixRowData (StatedOmega (StatedQuadMinus 4 F b c)) z₀ t₀
      (stdComp (StatedOmega (StatedQuadMinus 4 F b c)) z₀)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r4c_map_rho {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ι : ZMod 2 →+* F) : ι.mapMatrix (rhoOmega (ZMod 2)) = rhoOmega F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoOmega]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r4c_map_blockDiag3 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ι : ZMod 2 →+* F) (A B C : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ι.mapMatrix (blockDiag3 (ZMod 2) 6 A B C) =
      blockDiag3 F 6 (ι.mapMatrix A) (ι.mapMatrix B) (ι.mapMatrix C) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blockDiag3, Matrix.of_apply]
  split_ifs <;> simp [Matrix.one_apply]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r5c_map_blockDiag3 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ι : ZMod 2 →+* F) (A B C : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ι.mapMatrix (blockDiag3 (ZMod 2) 7 A B C) =
      blockDiag3 F 7 (ι.mapMatrix A) (ι.mapMatrix B) (ι.mapMatrix C) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blockDiag3, Matrix.of_apply]
  split_ifs <;> simp [Matrix.one_apply]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r5p_vanish {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (g : Matrix (Fin 7) (Fin 7) F)
    (hg : blockDiag3 F 7 (rhoOmega F) (rhoOmega F) (rhoOmega F) * g =
      g * blockDiag3 F 7 (rhoOmega F) (rhoOmega F) (rhoOmega F)) :
    (∀ i : Fin 6, g i.castSucc (Fin.last 6) = 0) ∧ ∀ j : Fin 6, g (Fin.last 6) j.castSucc = 0 := by
  have e : ∀ i j : Fin 7,
      ∑ k, blockDiag3 F 7 (rhoOmega F) (rhoOmega F) (rhoOmega F) i k * g k j =
      ∑ k, g i k * blockDiag3 F 7 (rhoOmega F) (rhoOmega F) (rhoOmega F) k j := fun i j => by
    simpa only [Matrix.mul_apply] using congrFun (congrFun hg i) j
  simp only [Fin.sum_univ_seven] at e
  have e06 := e 0 6
  have e16 := e 1 6
  have e26 := e 2 6
  have e36 := e 3 6
  have e46 := e 4 6
  have e56 := e 5 6
  have e60 := e 6 0
  have e61 := e 6 1
  have e62 := e 6 2
  have e63 := e 6 3
  have e64 := e 6 4
  have e65 := e 6 5
  simp [blockDiag3, rhoOmega] at e06 e16 e26 e36 e46 e56 e60 e61 e62 e63 e64 e65
  have h16 : g 1 6 = 0 := by rw [e06, e16]
  have h36 : g 3 6 = 0 := by rw [e26, e36]
  have h56 : g 5 6 = 0 := by rw [e46, e56]
  have h61 : g 6 1 = 0 := by rw [← e60, e61]
  have h63 : g 6 3 = 0 := by rw [← e62, e63]
  have h65 : g 6 5 = 0 := by rw [← e64, e65]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    exacts [e16, h16, e36, h36, e56, h56]
  · fin_cases j
    exacts [e61, h61, e63, h63, e65, h65]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r4p_model (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) :
    ∃ (L : Type) (_ : Field L) (ℓ : L →+* Matrix (Fin 2) (Fin 2) F) (ω : L),
      Nat.card L = 4 ∧ ℓ ω = rhoOmega F ∧
      ∀ g : Matrix (Fin 2) (Fin 2) F, rhoOmega F * g = g * rhoOmega F → ∃ a : L, ℓ a = g := by
  have hsq : ∀ r : F, r ^ 2 = r := fun r => by
    have := FiniteField.pow_card r
    rwa [hF] at this
  have : Fact (∀ r : F, r ^ 2 ≠ 1 + 1 * r) := ⟨fun r hr => by
    have h := hsq r
    exact one_ne_zero (by linear_combination h - hr)⟩
  have hM : rhoOmega F * rhoOmega F =
      (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (1 : F) • rhoOmega F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhoOmega, Matrix.mul_apply, Fin.sum_univ_two]
  let ℓ : QuadraticAlgebra F 1 1 →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    QuadraticAlgebra.lift ⟨rhoOmega F, hM⟩
  refine ⟨QuadraticAlgebra F 1 1, inferInstance, ℓ.toRingHom, QuadraticAlgebra.omega, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (QuadraticAlgebra.equivProd 1 1), Nat.card_prod, Nat.card_eq_fintype_card,
      hF]
  · simp [ℓ]
  · intro g hg
    refine ⟨⟨g 0 0, g 0 1⟩, ?_⟩
    have e00 := congrFun (congrFun hg 0) 0
    have e01 := congrFun (congrFun hg 0) 1
    simp [rhoOmega, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ℓ, rhoOmega, QuadraticAlgebra.lift_apply_apply, e00, e01]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
