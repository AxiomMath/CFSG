module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.H1431cLieEightUni
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SympInnerExport
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSL
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSU
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSp
import CFSG.LinearAlgebra.LinearGroups.UnitaryOrder
import CFSG.RankThree.Classical.SteinbergBJUnitaryTwoBlock
import CFSG.RankThree.CentralLift.DefiningUnitary
import CFSG.ClassicalGroups.UnitaryFlag.GroupData
import CFSG.LocalAnalysis.ComponentInitial.FieldUnitaryHermitian
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable
import CFSG.RankThree.PartOne.KC.UnitaryCrossPrimeSpecial
import CFSG.RankThree.PartOne.KC.SymplecticIsotypicFixed
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.SpecificGroups.ZGroup

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H1431c

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (LieOrderBridge)
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.LocalAnalysis.ComponentInitial

section Generic

variable {G : Type*} [Group G]

end Generic

section Factors

variable {r : ℕ} {K : Type} [Field K] [Finite K]

theorem lieSEightSp_gl_card_ne (hLO : LieOrderBridge) {E : Type} [Field E] [Fintype E] {g m : ℕ}
    (hg : 3 ≤ g) (hEc : Fintype.card E = 2 ^ g) {A : Subgroup (StatedSp r K)}
    (φ : A ≃* Matrix.GeneralLinearGroup (Fin m) E) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    Nat.card (↥((⁅A, A⁆).map (SymplecticFlag.proj r K)) ⧸
      Subgroup.center ↥((⁅A, A⁆).map (SymplecticFlag.proj r K))) ≠ 1056706560 := by
  classical
  have hm : 2 ≤ m := by
    by_contra hlt
    have := lieSEightSp_isSolvable_gl_of_le_one (E := E) (not_le.1 hlt |> Nat.lt_succ_iff.1)
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  have h8 : 8 ≤ 2 ^ g := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hX := slFactorFacts_holds E m hm (fun _ => by rw [hEc]; omega)
  let θ : Matrix.SpecialLinearGroup (Fin m) E →* Matrix.GeneralLinearGroup (Fin m) E :=
    Matrix.SpecialLinearGroup.toGL
  have hθ : θ.range = commutator (Matrix.GeneralLinearGroup (Fin m) E) := by
    refine lieSEightSp_range_eq_commutator_of_perfect θ hX.perfect
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin m) E →* Eˣ) fun g hg => ?_
    rw [MonoidHom.mem_ker] at hg
    have hdet : (g : Matrix (Fin m) (Fin m) E).det = 1 := by
      have := congrArg Units.val hg
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
    exact ⟨⟨g, hdet⟩, Units.ext rfl⟩
  obtain ⟨f, hf, hker⟩ := lieSEightSp_exists_cover_of_range (SymplecticFlag.proj r K)
    lieSEightSp_ker_proj_le_center (A.subtype.comp (φ.symm.toMonoidHom.comp θ))
    (Subtype.val_injective.comp (φ.symm.injective.comp Matrix.SpecialLinearGroup.toGL_injective))
    (HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ θ hθ)
  exact lieSEight_slQuot_card_ne hLO hm hg hEc f hf hker

theorem lieSEightSp_isSolvable_sesqUnitaryGroup_of_le_one {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {Hf : W →ₛₗ[hE.bar] W →ₗ[E] E} (hm : Module.finrank E W ≤ 1) :
    Group.IsSolvable ↥(sesqUnitaryGroup Hf) := by
  refine Group.isSolvable_of_comm fun a b => Subtype.ext (Units.ext ?_)
  have := (CFSG.RankThree.PartOne.KCUnitary.End_commute_of_finrank_le_one (E := E) (W := W)
    hm ((a : LinearMap.GeneralLinearGroup E W) : Module.End E W)
    ((b : LinearMap.GeneralLinearGroup E W) : Module.End E W)).eq
  simpa [Subgroup.coe_mul, Units.val_mul] using this

open CFSG.RankThree.CentralLift CFSG.RankThree.Classical CFSG.ClassicalGroups.UnitaryFlag in
theorem lieSEightSp_gu_card_ne (hLO : LieOrderBridge) {g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData 2 g E) (hg : 3 ≤ g) {V : Type} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {Hf : V →ₛₗ[hE.bar] V →ₗ[E] E} (hHf : Hf.IsSymm)
    (hHfl : Hf.SeparatingLeft) {m : ℕ} (b : Module.Basis (Fin m) E V)
    (hb : ∀ i j, Hf (b i) (b j) = if i = j then 1 else 0) {A : Subgroup (StatedSp r K)}
    (φ : A ≃* sesqUnitaryGroup Hf) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    Nat.card (↥((⁅A, A⁆).map (SymplecticFlag.proj r K)) ⧸
      Subgroup.center ↥((⁅A, A⁆).map (SymplecticFlag.proj r K))) ≠ 1056706560 := by
  classical
  have hfin : Module.finrank E V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hm : 2 ≤ m := by
    by_contra hlt
    have := lieSEightSp_isSolvable_sesqUnitaryGroup_of_le_one hE
      (hfin ▸ (by omega : m ≤ 1) : Module.finrank E V ≤ 1) (Hf := Hf)
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  have h8 : 8 ≤ 2 ^ g := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have := hE.finite
  have := Fintype.ofFinite E
  have : Fact (Nat.Prime 2) := ⟨hE.prime⟩
  have : CharP E 2 := hE.charP
  have hEcard : Fintype.card E = (2 ^ g) ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_eq_sq
  have : Finite ↥hE.fixedField := inferInstance
  have : Fintype ↥hE.fixedField := Fintype.ofFinite _
  have hFcard : Fintype.card ↥hE.fixedField = 2 ^ g := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_fixedField
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  ·
    obtain rfl : m = 2 := by omega
    obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_SL2 hE hHf hHfl hfin
    have hX := slFactorFacts_holds ↥hE.fixedField 2 le_rfl (fun _ => by rw [hFcard]; omega)
    obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ
      hX.perfect e
    obtain ⟨f, hf, hker⟩ := lieSEightSp_exists_cover_of_range (SymplecticFlag.proj r K)
      lieSEightSp_ker_proj_le_center ψ hψi hψ
    exact lieSEight_slQuot_card_ne hLO le_rfl hg hFcard f hf hker
  ·
    have hnq : (m, 2 ^ g) ≠ (3, 2) := by
      intro h
      have h2 := congrArg Prod.snd h
      simp only at h2
      omega
    have hX := suFactorFacts_holds E m (2 ^ g) hEcard hm3 hnq
    obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_gramSU hE b
      (G := (1 : Matrix (Fin m) (Fin m) E)) (fun i j => by rw [hb i j, Matrix.one_apply])
    have hSUeq : StatedSU m (2 ^ g) E = gramSU hE (1 : Matrix (Fin m) (Fin m) E) :=
      unitarySU_eq_gramSU hE m
    let e' : ↥(sesqSpecialUnitaryGroup Hf) ≃* ↥(StatedSU m (2 ^ g) E) :=
      e.trans (MulEquiv.subgroupCongr hSUeq.symm)
    obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ
      hX.perfect e'
    obtain ⟨f, hf, hker⟩ := lieSEightSp_exists_cover_of_range (SymplecticFlag.proj r K)
      lieSEightSp_ker_proj_le_center ψ hψi hψ
    exact lieSEight_suQuot_card_ne hLO (Q := 2 ^ g) (g := g) rfl hm3 (by omega) hEcard hnq f hf
      hker

end Factors

end CFSG.LocalAnalysis.GLTheoremA.H1431c

end
