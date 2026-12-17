module

public import CFSG.RankThree.PartTwo.Sec4.LThreePiTypes
public import CFSG.RankThree.PartTwo.Sec4.StatementsComponents

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projImage)
open Matrix (ProjGenLinGroup)

variable {G : Type*} [Group G] [Finite G]

@[expose] def InducesTypeOn (L : Subgroup G) (x : G) (k : ℕ) : Prop :=
  ∃ (hx : x ∈ Subgroup.normalizer (L : Set G)) (π : Bool) (p f : ℕ) (K : Type) (_ : Field K)
    (_ : PiField π p f K) (_ : ModThree π (p ^ f))
    (e : L ⧸ aschbacherSolvableCore 3 L ≃* projImage (slPi π 3 (p ^ f) K))
    (y : GL (Fin 3) K), y ∈ glPi π 3 (p ^ f) K ∧ Type123 π (p ^ f) K y k ∧
      ∀ z : L ⧸ aschbacherSolvableCore 3 L,
        ((e (thetaQuotMulAut L (L.normalizerMonoidHom ⟨x, hx⟩) z) :
            ProjGenLinGroup (Fin 3) K)) =
          ProjGenLinGroup.mk y * (e z : ProjGenLinGroup (Fin 3) K) * (ProjGenLinGroup.mk y)⁻¹

@[expose] def IsTypeCOn (E L : Subgroup G) : Prop :=
  ∃ (π : Bool) (p f : ℕ) (K : Type) (_ : Field K) (_ : PiField π p f K)
    (_ : ModThree π (p ^ f))
    (e : L ⧸ aschbacherSolvableCore 3 L ≃* projImage (slPi π 3 (p ^ f) K))
    (D : Subgroup (GL (Fin 3) K)), IsTypeC π (p ^ f) K D ∧
      (∀ τ ∈ autThetaQuot E L, ∃ y ∈ D, ∀ z : L ⧸ aschbacherSolvableCore 3 L,
        ((e (τ z) : ProjGenLinGroup (Fin 3) K)) =
          ProjGenLinGroup.mk y * (e z : ProjGenLinGroup (Fin 3) K) * (ProjGenLinGroup.mk y)⁻¹) ∧
      ∀ y ∈ D, ∃ τ ∈ autThetaQuot E L, ∀ z : L ⧸ aschbacherSolvableCore 3 L,
        ((e (τ z) : ProjGenLinGroup (Fin 3) K)) =
          ProjGenLinGroup.mk y * (e z : ProjGenLinGroup (Fin 3) K) * (ProjGenLinGroup.mk y)⁻¹

@[expose] def IsHeisCentral (X : Type) [Group X] (Y : Type) [Group Y] : Prop :=
  ∃ U V : Subgroup X, U ⊔ V = ⊤ ∧ (∀ u ∈ U, ∀ v ∈ V, u * v = v * u) ∧ IsHeisThree U ∧
    Nonempty (V ≃* Y) ∧ Nat.card (U ⊓ V : Subgroup X) = 3

@[expose] def IsSLThreePiTwo (X : Type) [Group X] : Prop :=
  ∃ (L₀ : Subgroup X) (hL : L₀.Normal) (u a : X), IsSLThreePi L₀ ∧
    u ∈ Subgroup.centralizer (L₀ : Set X) ∧ u ∉ L₀ ∧ orderOf u = 3 ∧ a ^ 3 = 1 ∧
    L₀ ⊔ Subgroup.closure {u, a} = ⊤ ∧ u * a * u⁻¹ * a⁻¹ ≠ 1 ∧
    u * a * u⁻¹ * a⁻¹ ∈ L₀ ⊓ Subgroup.centralizer (L₀ : Set X) ∧
    ∃ (π : Bool) (p f : ℕ) (K : Type) (_ : Field K) (_ : PiField π p f K)
      (_ : ModThree π (p ^ f)) (e : L₀ ≃* slPi π 3 (p ^ f) K) (y : GL (Fin 3) K),
      y ∈ glPi π 3 (p ^ f) K ∧ Type123 π (p ^ f) K y 3 ∧
        ∀ z : L₀, ((e ⟨a * z * a⁻¹, hL.conj_mem z z.2 a⟩ : GL (Fin 3) K)) =
          y * (e z : GL (Fin 3) K) * y⁻¹

end CFSG.RankThree.PartTwo.Sec4

end

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159
open CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher (glAut coe_glAut)
variable {K : Type} [Field K]

public theorem hessGlAutC (σ : K ≃+* K) : glAut σ (cycThree : GL (Fin 3) K) = cycThree := by
  apply Units.ext
  rw [coe_glAut, coe_cycThree]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CFSG.RankThree.PartTwo.Sec15.Liebeck159

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159
open CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher (glAut coe_glAut)
variable {K : Type} [Field K] {τ : K}

public theorem hessGlAutD (hτ : τ ^ 3 = 1) {σ : K ≃+* K} (hσ : σ τ = τ) :
    glAut σ (diagTau hτ) = diagTau hτ := by
  apply Units.ext
  rw [coe_glAut, coe_diagTau]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hσ]

end CFSG.RankThree.PartTwo.Sec15.Liebeck159

namespace CFSG.RankThree.PartTwo.Sec19.Step1914MoreSProof
open Matrix
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.LowTwoRank
open CFSG.Assembly.RankThreeEven (projImage)
variable {K : Type} [Field K]

public theorem isTypeC_map_conj {π : Bool} {q : ℕ} {D : Subgroup (GL (Fin 3) K)}
    (hD : IsTypeC π q K D) {g : GL (Fin 3) K} (hg : g ∈ glPi π 3 q K) :
    IsTypeC π q K (D.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨hDH, hD3, hD9, b, hb, hbD⟩ := hD
  have hconj : ∀ d : GL (Fin 3) K, (MulAut.conj g).toMonoidHom d = g * d * g⁻¹ := fun d => rfl
  refine ⟨?_, ?_, ?_, fun i => (g : Matrix (Fin 3) (Fin 3) K) *ᵥ b i, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    rw [hconj]
    exact mul_mem (mul_mem hg (hDH hd)) (inv_mem hg)
  · rintro _ ⟨d, hd, rfl⟩
    rw [hconj, conj_pow]
    have h3 := hD3 d hd
    rw [commute_of_mem_statedScalars h3 g, mul_inv_cancel_right]
    exact h3
  · have hmap : (D.map (MulAut.conj g).toMonoidHom).map
        (QuotientGroup.mk' (StatedScalars (Fin 3) K)) =
        (D.map (QuotientGroup.mk' (StatedScalars (Fin 3) K))).map
          (MulAut.conj (QuotientGroup.mk' (StatedScalars (Fin 3) K) g)).toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    rw [hmap, Subgroup.card_map_of_injective (MulAut.conj _).injective, hD9]
  · have hinj : LinearMap.ker (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) K)) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v w hvw
      have h1 := congrArg (fun u => ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ u) hvw
      simpa [Matrix.mulVec_mulVec] using h1
    have h : LinearIndependent K ((Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) K)) ∘ b) :=
      hb.map' _ hinj
    exact h
  · rintro _ ⟨d, hd, rfl⟩ i
    obtain ⟨c, hc⟩ := hbD d hd i
    refine ⟨c, ?_⟩
    rw [hconj, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]

end CFSG.RankThree.PartTwo.Sec19.Step1914MoreSProof
