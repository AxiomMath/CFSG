module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SympInnerExport
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable
import CFSG.Mathlib.Data.Nat.Factorial.NatCast
import CFSG.Mathlib.Data.Nat.PrimeFin
import CFSG.Mathlib.GroupTheory.SpecificGroups.ZGroup
import CFSG.Shared.LocalAnalysis.ComponentInitial.TwoPrimeSolvable

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I167

open CFSG.Open CFSG.Open.StatedAPI CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp (LieFactorData SLFactorFacts SUFactorFacts SpFactorFacts
  SpFourTwoFacts)
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp (IsLieFactorOf components_of_orbit_family_lieFactor)
open Polynomial CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCPrimary
  CFSG.RankThree.PartOne.KCSpIsotypic
open CFSG.RankThree.PartOne.KCOrthogonal (reciprocalPolynomial)
open CFSG.RankThree.CentralLift CFSG.ClassicalGroups.UnitaryFlag

@[expose] def I167CSpFactor (p ℓ q : ℕ) (K : Type) [Field K] (X : Type) [inst : Group X] : Prop :=
  letI := inst
  (∃ (m j : ℕ) (E : Type) (_ : Field E) (_ : Fintype E), 2 ≤ m ∧ 1 ≤ j ∧ ringChar E = ℓ ∧
      Fintype.card E = q ^ j ∧ (m = 2 → 4 ≤ Fintype.card E) ∧ (m = 2 ∨ p ∣ Fintype.card E - 1) ∧
      Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin m) E))
  ∨ (∃ (m j q' : ℕ) (E : Type) (_ : Field E) (_ : Fintype E), 3 ≤ m ∧ 1 ≤ j ∧
      ringChar E = ℓ ∧ q' = q ^ j ∧ Fintype.card E = q' ^ 2 ∧ (m, q') ≠ (3, 2) ∧
      Nonempty (X ≃* ↥(StatedSU m q' E)))
  ∨ (q = Nat.card K ∧ ringChar K = ℓ ∧ ∃ s : ℕ, 2 ≤ s ∧ (s, Nat.card K) ≠ (2, 2) ∧
      Nonempty (X ≃* StatedSp s K))
  ∨ (q = Nat.card K ∧ ringChar K = ℓ ∧ Nat.card K = 2 ∧
      Nonempty (X ≃* ↥(commutator (StatedSp 2 K))))

private abbrev GoodOver (p : ℕ) (ℓ : ℕ) {r : ℕ} {K : Type} [Field K]
    (H : Subgroup (StatedSp r K)) : Prop :=
  IsLieFactorOf (fun X inst => by
    letI := inst
    exact LieFactorData ℓ X ∧ I167CSpFactor p ℓ (Nat.card K) K X) H

private theorem i167CS_good_sp_one {p r : ℕ} {K : Type} [Field K] [Finite K]
    (hSL : SLFactorFacts) {A : Subgroup (StatedSp r K)} (φ : A ≃* StatedSp 1 K)
    (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) : GoodOver p (ringChar K) ⁅A, A⁆ := by
  classical
  have := Fintype.ofFinite K
  let e1 : Matrix.SpecialLinearGroup (Fin 2) K ≃* StatedSp 1 K :=
    CFSG.ClassicalInvolution.Models.SymplecticPairs.longBlockEquivOne K
  have h4 : 4 ≤ Fintype.card K := HardMathSupport.Solomon.Coordinator.LieComp.four_le_card_of_equiv_sl_two (φ.trans e1.symm) hQ
  have hX := hSL K 2 le_rfl (fun _ => h4)
  have hfac : I167CSpFactor p (ringChar K) (Nat.card K) K
      (Matrix.SpecialLinearGroup (Fin 2) K) := by
    refine Or.inl ⟨2, 1, K, inferInstance, inferInstance, le_rfl, le_rfl, rfl, ?_, ?_,
      Or.inl rfl, ⟨MulEquiv.refl _⟩⟩
    · rw [Nat.card_eq_fintype_card, pow_one]
    · intro _
      exact h4
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) K, inferInstance, inferInstance,
    A.subtype.comp (φ.symm.toMonoidHom.comp e1.toMonoidHom),
    Subtype.val_injective.comp (φ.symm.injective.comp e1.injective),
    HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ _ (HardMathSupport.Solomon.Coordinator.LieComp.range_equiv_eq_commutator e1 hX.perfect),
    ⟨hX, hfac⟩⟩

private theorem i167CS_good_sp_two_two {p r : ℕ} {K : Type} [Field K] [Fintype K]
    (hSp42 : SpFourTwoFacts) (hc2 : Fintype.card K = 2) {A : Subgroup (StatedSp r K)}
    (φ : A ≃* StatedSp 2 K) (_hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    GoodOver p (ringChar K) ⁅A, A⁆ := by
  classical
  have hX := hSp42 K hc2
  have h2 : ringChar K = 2 := ringChar_eq_two_of_card_eq_two hc2
  have hfac : I167CSpFactor p (ringChar K) (Nat.card K) K
      ↥(commutator ↥(StatedSp 2 K)) := by
    refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ⟨MulEquiv.refl _⟩⟩))
    rw [Nat.card_eq_fintype_card]
    exact hc2
  refine ⟨↥(commutator ↥(StatedSp 2 K)), inferInstance, inferInstance,
    A.subtype.comp (φ.symm.toMonoidHom.comp (commutator ↥(StatedSp 2 K)).subtype),
    Subtype.val_injective.comp (φ.symm.injective.comp Subtype.val_injective),
    HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ _ (Subgroup.range_subtype _),
    ⟨h2 ▸ hX, hfac⟩⟩

private theorem i167CS_good_sp_generic {p r s : ℕ} {K : Type} [Field K] [Fintype K]
    (hSp : SpFactorFacts) (hs2 : 2 ≤ s) (hspecial : ¬ (s = 2 ∧ Fintype.card K = 2))
    {A : Subgroup (StatedSp r K)} (φ : A ≃* StatedSp s K)
    (_hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) : GoodOver p (ringChar K) ⁅A, A⁆ := by
  classical
  have hne : (s, Fintype.card K) ≠ (2, 2) := fun h =>
    hspecial ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hne' : (s, Nat.card K) ≠ (2, 2) := by
    rwa [Nat.card_eq_fintype_card]
  have hX := hSp K s hs2 hne
  have hθ : (MonoidHom.id ↥(StatedSp s K)).range = commutator ↥(StatedSp s K) := by
    rw [MonoidHom.range_eq_top.2 Function.surjective_id, hX.perfect]
  have hfac : I167CSpFactor p (ringChar K) (Nat.card K) K ↥(StatedSp s K) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, s, hs2, hne', ⟨MulEquiv.refl _⟩⟩))
  refine ⟨↥(StatedSp s K), inferInstance, inferInstance,
    A.subtype.comp (φ.symm.toMonoidHom.comp (MonoidHom.id _)),
    Subtype.val_injective.comp (φ.symm.injective.comp Function.injective_id),
    HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ _ hθ, ⟨hX, hfac⟩⟩

private theorem i167CS_good_sp {p r : ℕ} {K : Type} [Field K] [Finite K] {ℓ : ℕ}
    (hKℓ : ringChar K = ℓ) (hSL : SLFactorFacts) (hSp : SpFactorFacts) (hSp42 : SpFourTwoFacts)
    {A : Subgroup (StatedSp r K)} {s : ℕ} (hs : 1 ≤ s) (φ : A ≃* StatedSp s K)
    (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) : GoodOver p ℓ ⁅A, A⁆ := by
  classical
  have := Fintype.ofFinite K
  subst hKℓ
  by_cases hs1 : s = 1
  · subst hs1
    exact i167CS_good_sp_one hSL φ hQ
  · have hs2 : 2 ≤ s := by omega
    by_cases hspecial : s = 2 ∧ Fintype.card K = 2
    · obtain ⟨rfl, hc2⟩ := hspecial
      exact i167CS_good_sp_two_two hSp42 hc2 φ hQ
    · exact i167CS_good_sp_generic hSp hs2 hspecial φ hQ

private theorem i167CS_good_gl {p r : ℕ} {K : Type} [Field K] {ℓ : ℕ} {E : Type} [Field E]
    [Fintype E] {j : ℕ} (hEℓ : ringChar E = ℓ) (hj : 1 ≤ j)
    (hEc : Fintype.card E = Nat.card K ^ j) (hdvd : p ∣ Fintype.card E - 1)
    (h4 : 4 ≤ Fintype.card E) (hSL : SLFactorFacts) {m : ℕ} {A : Subgroup (StatedSp r K)}
    (φ : A ≃* Matrix.GeneralLinearGroup (Fin m) E) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    GoodOver p ℓ ⁅A, A⁆ := by
  classical
  have hm : 2 ≤ m := by
    by_contra hlt
    have := lieSEightSp_isSolvable_gl_of_le_one (E := E) (not_le.1 hlt |> Nat.lt_succ_iff.1)
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  have hX := hSL E m hm (fun _ => h4)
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
  have hfac : I167CSpFactor p ℓ (Nat.card K) K (Matrix.SpecialLinearGroup (Fin m) E) :=
    Or.inl ⟨m, j, E, inferInstance, inferInstance, hm, hj, hEℓ, hEc, (fun _ => h4), Or.inr hdvd,
      ⟨MulEquiv.refl _⟩⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin m) E, inferInstance, inferInstance,
    A.subtype.comp (φ.symm.toMonoidHom.comp θ),
    Subtype.val_injective.comp (φ.symm.injective.comp Matrix.SpecialLinearGroup.toGL_injective),
    HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ θ hθ, ⟨hEℓ ▸ hX, hfac⟩⟩

private theorem i167CS_isSolvable_sesqUnitaryGroup_small_large {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {Hf : W →ₛₗ[hE.bar] W →ₗ[E] E} (hHf : Hf.IsSymm)
    (hHfl : Hf.SeparatingLeft)
    (hsmall : Module.finrank E W ≤ 1 ∨ (¬ ((Module.finrank E W = 2 → 4 ≤ ℓ ^ g) ∧
      (Module.finrank E W = 3 → 3 ≤ ℓ ^ g)))) (hq2 : 2 ≤ ℓ ^ g)
    (hm : 2 ≤ Module.finrank E W) : Group.IsSolvable ↥(sesqUnitaryGroup Hf) := by
  have := StandardType.kitTame_finite_generalLinearGroup hE (W := W)
  have hq : ¬ ((Module.finrank E W = 2 → 4 ≤ ℓ ^ g) ∧ (Module.finrank E W = 3 → 3 ≤ ℓ ^ g)) := by
    rcases hsmall with h | h
    · omega
    · exact h
  obtain ⟨hcard, -⟩ := CFSG.LinearGroups.unitary_full_group_order hE hHf hHfl
    rfl (by omega : 1 ≤ Module.finrank E W)
  have hexc : (Module.finrank E W = 2 ∧ ℓ ^ g = 2) ∨ (Module.finrank E W = 2 ∧ ℓ ^ g = 3) ∨
      (Module.finrank E W = 3 ∧ ℓ ^ g = 2) := by
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2, h3⟩ := hn
    refine hq ⟨fun h2' => ?_, fun h3' => ?_⟩
    · by_contra hlt
      rcases (show ℓ ^ g = 2 ∨ ℓ ^ g = 3 by omega) with hQ | hQ
      · exact h1 h2' hQ
      · exact h2 h2' hQ
    · by_contra hlt
      exact h3 h3' (by omega)
  rcases hexc with ⟨hm2, hQ⟩ | ⟨hm2, hQ⟩ | ⟨hm3, hQ⟩
  · rw [hm2, hQ] at hcard
    have e : ((2 : ℕ) : ℤ) ^ (2 * (2 - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 2, (((2 : ℕ) : ℤ) ^ i - (-1) ^ i) = 18 := by decide +kernel
    have h18 : Nat.card ↥(sesqUnitaryGroup Hf) = 18 := by exact_mod_cast hcard.trans e
    exact HardMathSupport.Solomon.Coordinator.LieComp.isSolvable_of_card_two_three (a := 1) (b := 2) (by norm_num) (by norm_num)
      (by rw [h18]; norm_num)
  · rw [hm2, hQ] at hcard
    have e : ((3 : ℕ) : ℤ) ^ (2 * (2 - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 2, (((3 : ℕ) : ℤ) ^ i - (-1) ^ i) = 96 := by decide +kernel
    have h96 : Nat.card ↥(sesqUnitaryGroup Hf) = 96 := by exact_mod_cast hcard.trans e
    exact HardMathSupport.Solomon.Coordinator.LieComp.isSolvable_of_card_two_three (a := 5) (b := 1) (by norm_num) (by norm_num)
      (by rw [h96]; norm_num)
  · rw [hm3, hQ] at hcard
    have e : ((2 : ℕ) : ℤ) ^ (3 * (3 - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 3, (((2 : ℕ) : ℤ) ^ i - (-1) ^ i) = 648 := by decide +kernel
    have h648 : Nat.card ↥(sesqUnitaryGroup Hf) = 648 := by exact_mod_cast hcard.trans e
    exact HardMathSupport.Solomon.Coordinator.LieComp.isSolvable_of_card_two_three (a := 3) (b := 4) (by norm_num) (by norm_num)
      (by rw [h648]; norm_num)

private theorem i167CS_isSolvable_sesqUnitaryGroup_small_comm {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {Hf : W →ₛₗ[hE.bar] W →ₗ[E] E} (_hHf : Hf.IsSymm)
    (_hHfl : Hf.SeparatingLeft) (hm : ¬ 2 ≤ Module.finrank E W) :
    Group.IsSolvable ↥(sesqUnitaryGroup Hf) := by
  have := StandardType.kitTame_finite_generalLinearGroup hE (W := W)
  refine Group.isSolvable_of_comm fun a b => Subtype.ext (Units.ext ?_)
  have := (CFSG.RankThree.PartOne.KCUnitary.End_commute_of_finrank_le_one (E := E) (W := W)
    (by omega) ((a : LinearMap.GeneralLinearGroup E W) : Module.End E W)
    ((b : LinearMap.GeneralLinearGroup E W) : Module.End E W)).eq
  simpa [Subgroup.coe_mul, Units.val_mul] using this

private theorem i167CS_good_gu_two {p r : ℕ} {K : Type} [Field K] {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) [Fintype ↥hE.fixedField] {d : ℕ} (hd : 1 ≤ d) (hSL : SLFactorFacts)
    {V : Type}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {Hf : V →ₛₗ[hE.bar] V →ₗ[E] E}
    (hHf : Hf.IsSymm) (hHfl : Hf.SeparatingLeft) {m : ℕ} (hfin : Module.finrank E V = m)
    (hm : 2 ≤ m) (hm3 : m < 3) (hFcard : Fintype.card ↥hE.fixedField = ℓ ^ g)
    (hq2 : m = 2 → 4 ≤ ℓ ^ g) (hFℓ : ringChar ↥hE.fixedField = ℓ)
    (hFq : Fintype.card ↥hE.fixedField = Nat.card K ^ d) {A : Subgroup (StatedSp r K)}
    (φ : A ≃* sesqUnitaryGroup Hf) (_hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    GoodOver p ℓ ⁅A, A⁆ := by
  obtain rfl : m = 2 := by omega
  obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_SL2 hE hHf hHfl hfin
  have hX := hSL ↥hE.fixedField 2 le_rfl (fun _ => by rw [hFcard]; exact hq2 rfl)
  obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ hX.perfect e
  have hX' : LieFactorData ℓ (Matrix.SpecialLinearGroup (Fin 2) ↥hE.fixedField) := by
    rw [hFℓ] at hX
    exact hX
  have hfac : I167CSpFactor p ℓ (Nat.card K) K
      (Matrix.SpecialLinearGroup (Fin 2) ↥hE.fixedField) :=
    Or.inl ⟨2, d, ↥hE.fixedField, inferInstance, inferInstance, le_rfl, hd, hFℓ, hFq,
      (fun _ => by rw [hFcard]; exact hq2 rfl), Or.inl rfl, ⟨MulEquiv.refl _⟩⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) ↥hE.fixedField, inferInstance, inferInstance, ψ,
    hψi, hψ, ⟨hX', hfac⟩⟩

private theorem i167CS_good_gu_three {p r : ℕ} {K : Type} [Field K] {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) [Fintype E] [Fintype ↥hE.fixedField] {d : ℕ} (hd : 1 ≤ d)
    (hSU : SUFactorFacts) {V : Type}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {Hf : V →ₛₗ[hE.bar] V →ₗ[E] E}
    (hHf : Hf.IsSymm) (hHfl : Hf.SeparatingLeft) {m : ℕ} (hfin : Module.finrank E V = m)
    (b : Module.Basis (Fin m) E V) (hb : ∀ i j, Hf (b i) (b j) = if i = j then 1 else 0)
    (hEℓ : ringChar E = ℓ) (hEcard : Fintype.card E = (ℓ ^ g) ^ 2)
    (hFcard : Fintype.card ↥hE.fixedField = ℓ ^ g)
    (hFq : Fintype.card ↥hE.fixedField = Nat.card K ^ d) (hq3 : m = 3 → 3 ≤ ℓ ^ g)
    (hm3 : 3 ≤ m) {A : Subgroup (StatedSp r K)} (φ : A ≃* sesqUnitaryGroup Hf)
    (_hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) : GoodOver p ℓ ⁅A, A⁆ := by
  have hnq : (m, ℓ ^ g) ≠ (3, 2) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    have := hq3 h1
    omega
  have hX := hSU E m (ℓ ^ g) hEcard hm3 hnq
  obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_gramSU hE b
    (G := (1 : Matrix (Fin m) (Fin m) E)) (fun i j => by rw [hb i j, Matrix.one_apply])
  have hSUeq : StatedSU m (ℓ ^ g) E = gramSU hE (1 : Matrix (Fin m) (Fin m) E) :=
    unitarySU_eq_gramSU hE m
  let e' : ↥(sesqSpecialUnitaryGroup Hf) ≃* ↥(StatedSU m (ℓ ^ g) E) :=
    e.trans (MulEquiv.subgroupCongr hSUeq.symm)
  obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ hX.perfect e'
  have hX' : LieFactorData ℓ ↥(StatedSU m (ℓ ^ g) E) := by
    rw [hEℓ] at hX
    exact hX
  have hq' : ℓ ^ g = Nat.card K ^ d := by
    rw [← hFcard, hFq]
  have hfac : I167CSpFactor p ℓ (Nat.card K) K ↥(StatedSU m (ℓ ^ g) E) :=
    Or.inr (Or.inl ⟨m, d, ℓ ^ g, E, inferInstance, inferInstance, hm3, hd, hEℓ, hq',
      hEcard, hnq, ⟨MulEquiv.refl _⟩⟩)
  exact ⟨↥(StatedSU m (ℓ ^ g) E), inferInstance, inferInstance, ψ, hψi, hψ, ⟨hX', hfac⟩⟩

private theorem i167CS_good_gu {p r : ℕ} {K : Type} [Field K] {ℓ g : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ g E) {f d : ℕ} (hK : Nat.card K = ℓ ^ f) (hd : 1 ≤ d)
    (hg : g = f * d) (hSL : SLFactorFacts) (hSU : SUFactorFacts) {V : Type}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {Hf : V →ₛₗ[hE.bar] V →ₗ[E] E}
    (hHf : Hf.IsSymm) (hHfl : Hf.SeparatingLeft) {m : ℕ} (b : Module.Basis (Fin m) E V)
    (hb : ∀ i j, Hf (b i) (b j) = if i = j then 1 else 0) {A : Subgroup (StatedSp r K)}
    (φ : A ≃* sesqUnitaryGroup Hf) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    GoodOver p ℓ ⁅A, A⁆ := by
  classical
  have hfin : Module.finrank E V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsolv : ¬ (Module.finrank E V ≤ 1 ∨ ¬ ((Module.finrank E V = 2 → 4 ≤ ℓ ^ g) ∧
      (Module.finrank E V = 3 → 3 ≤ ℓ ^ g))) := fun h => by
    have := HardMathSupport.Solomon.Coordinator.LieComp.isSolvable_sesqUnitaryGroup_of_small hE hHf hHfl h
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  rw [hfin] at hsolv
  push Not at hsolv
  obtain ⟨hm, hq2, hq3⟩ := hsolv
  have := hE.finite
  have := Fintype.ofFinite E
  have : Fact ℓ.Prime := ⟨hE.prime⟩
  have : CharP E ℓ := hE.charP
  have hEℓ : ringChar E = ℓ := ringChar.eq E ℓ
  have hEcard : Fintype.card E = (ℓ ^ g) ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_eq_sq
  have : Finite ↥hE.fixedField := inferInstance
  have : Fintype ↥hE.fixedField := Fintype.ofFinite _
  have hFcard : Fintype.card ↥hE.fixedField = ℓ ^ g := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_fixedField
  have : CharP ↥hE.fixedField ℓ := charP_of_card_eq_prime_pow (f := g) hFcard
  have hFℓ : ringChar ↥hE.fixedField = ℓ := ringChar.eq _ ℓ
  have hFq : Fintype.card ↥hE.fixedField = Nat.card K ^ d := by
    rw [hFcard, hg, hK, pow_mul]
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · exact i167CS_good_gu_two hE hd hSL hHf hHfl hfin (by omega : 2 ≤ m) hm3 hFcard hq2 hFℓ hFq φ hQ
  · exact i167CS_good_gu_three hE hd hSU hHf hHfl hfin b hb hEℓ hEcard hFcard hFq hq3 hm3 φ hQ

private theorem i167CS_good_spSupported_fixed {r : ℕ} {K : Type} [Field K] [Finite K] {ℓ : ℕ}
    (hKℓ : ringChar K = ℓ) (hSL : SLFactorFacts) (hSp : SpFactorFacts) (hSp42 : SpFourTwoFacts)
    {f p : ℕ} {x : StatedSp r K} {a : StatedProj (StatedSp r K)}
    (hsq : Squarefree (minpoly K (spEnd x))) (blocks : SpPrimaryBlocks ℓ f p x a)
    (h : primaryFactors (spEnd x))
    (hQ : CFSG.IsQuasisimple ↥⁅spSupported x {(h : K[X])}, spSupported x {(h : K[X])}⁆)
    (h1 : (h : K[X]) = X - 1) :
    GoodOver p ℓ ⁅spSupported x {(h : K[X])}, spSupported x {(h : K[X])}⁆ := by
  obtain ⟨h0, hm⟩ := h
  change h0 = X - 1 at h1
  subst h1
  obtain ⟨φ, -⟩ := blocks.fixedFactor hm
  have : Nontrivial (primaryComponent (spEnd x) (X - 1)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (primaryComponent_ne_bot hsq hm)
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_mulEquiv_sesqUnitaryGroup_statedSp
    (B := (spForm r K).restrict (primaryComponent (spEnd x) (X - 1)))
    (fun v => spForm_isAlt (v : Fin r ⊕ Fin r → K)) blocks.fixed_nondegenerate
  have hs1 : 1 ≤ s := by
    have := Module.finrank_pos (R := K) (M := primaryComponent (spEnd x) (X - 1))
    omega
  exact i167CS_good_sp hKℓ hSL hSp hSp42 hs1 (φ.trans e) hQ

private theorem i167CS_good_spSupported_selfDual {r : ℕ} {K : Type} [Field K] [Finite K]
    {ℓ f p : ℕ} (hK : Nat.card K = ℓ ^ f) (hSL : SLFactorFacts) (hSU : SUFactorFacts)
    {x : StatedSp r K} {a : StatedProj (StatedSp r K)} (blocks : SpPrimaryBlocks ℓ f p x a)
    (h : primaryFactors (spEnd x))
    (hQ : CFSG.IsQuasisimple ↥⁅spSupported x {(h : K[X])}, spSupported x {(h : K[X])}⁆)
    (hself : reciprocalPolynomial (h : K[X]) = (h : K[X])) (h1 : (h : K[X]) ≠ X - 1) :
    GoodOver p ℓ ⁅spSupported x {(h : K[X])}, spSupported x {(h : K[X])}⁆ := by
  obtain ⟨d, hdeg, hpd, σ, -, -, -, -, -, hE, -, Hf, hHf, hHfl, -, ⟨e, he⟩, φ, hφ⟩ :=
    (blocks.selfDual h h1 hself).exists_half
  have hd : 1 ≤ d := by
    have hpos : 1 ≤ (h : K[X]).natDegree :=
      Irreducible.natDegree_pos (irreducible_of_mem_primaryFactors h.2)
    omega
  exact i167CS_good_gu (f := f) (d := d) hE hK hd rfl hSL hSU hHf hHfl e he φ hQ

private theorem i167CS_good_spSupported_paired {r : ℕ} {K : Type} [Field K] [Finite K]
    {ℓ f p : ℕ} (hp3 : 3 ≤ p) (hK : Nat.card K = ℓ ^ f) (hKℓ : ringChar K = ℓ)
    (hSL : SLFactorFacts) (hq : 2 ≤ ℓ ^ f) {x : StatedSp r K} {a : StatedProj (StatedSp r K)}
    (blocks : SpPrimaryBlocks ℓ f p x a) (h : primaryFactors (spEnd x))
    (hQ : CFSG.IsQuasisimple ↥⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆)
    (hself : ¬ (reciprocalPolynomial (h : K[X]) = (h : K[X]))) :
    GoodOver p ℓ ⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆ := by
  have hP := blocks.paired h (fun e => hself e.symm)
  obtain ⟨φ⟩ := hP.matrixFactor
  have : Finite (AdjoinRoot (h : K[X])) := Module.finite_of_finite K
  have := Fintype.ofFinite (AdjoinRoot (h : K[X]))
  have hEℓ : ringChar (AdjoinRoot (h : K[X])) = ℓ :=
    (Algebra.ringChar_eq K (AdjoinRoot (h : K[X]))).symm.trans hKℓ
  have hdeg : 1 ≤ (h : K[X]).natDegree :=
    Irreducible.natDegree_pos (irreducible_of_mem_primaryFactors h.2)
  have hEc : Fintype.card (AdjoinRoot (h : K[X])) = Nat.card K ^ (h : K[X]).natDegree := by
    rw [Fintype.card_eq_nat_card, hP.card_field, hK]
  have h4 : 4 ≤ Fintype.card (AdjoinRoot (h : K[X])) := by
    have hN : ℓ ^ f ≤ (ℓ ^ f) ^ (h : K[X]).natDegree := Nat.le_self_pow (by omega) _
    have hle := Nat.le_of_dvd (by omega) hP.dvd
    rw [Fintype.card_eq_nat_card, hP.card_field]
    omega
  have hdvd : p ∣ Fintype.card (AdjoinRoot (h : K[X])) - 1 := by
    rw [Fintype.card_eq_nat_card, hP.card_field]
    exact hP.dvd
  exact i167CS_good_gl (j := (h : K[X]).natDegree) hEℓ hdeg hEc hdvd h4 hSL φ hQ

private theorem i167CS_good_spSupported_of_factor {r : ℕ} {K : Type} [Field K] [Finite K]
    {ℓ f p : ℕ} (hp3 : 3 ≤ p) (hK : Nat.card K = ℓ ^ f)
    (hKℓ : ringChar K = ℓ) (hSL : SLFactorFacts) (hSU : SUFactorFacts) (hSp : SpFactorFacts)
    (hSp42 : SpFourTwoFacts) (hq : 2 ≤ ℓ ^ f) {x : StatedSp r K} {a : StatedProj (StatedSp r K)}
    (hsq : Squarefree (minpoly K (spEnd x))) (blocks : SpPrimaryBlocks ℓ f p x a)
    (h : primaryFactors (spEnd x))
    (hQ : CFSG.IsQuasisimple ↥⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆) :
    GoodOver p ℓ ⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆ := by
  by_cases hself : reciprocalPolynomial (h : K[X]) = h
  · have hO : ({(h : K[X]), reciprocalPolynomial (h : K[X])} : Set K[X]) = {(h : K[X])} := by
      rw [hself, Set.pair_eq_singleton]
    rw [hO] at hQ ⊢
    by_cases h1 : (h : K[X]) = X - 1
    · exact i167CS_good_spSupported_fixed hKℓ hSL hSp hSp42 hsq blocks h hQ h1
    · exact i167CS_good_spSupported_selfDual hK hSL hSU blocks h hQ hself h1
  · exact i167CS_good_spSupported_paired hp3 hK hKℓ hSL hq blocks h hQ hself

private theorem i167CS_lieComps_one {p r : ℕ} {K : Type} [Field K] [Finite K]
    (hKℓ : ringChar K = 2) (hSL : SLFactorFacts) (hSp : SpFactorFacts) (hSp42 : SpFourTwoFacts)
    (hr : 1 ≤ r) (x : StatedSp r K) (hx1 : x = 1) :
    ∀ K' : Subgroup (StatedProj (StatedSp r K)),
      IsComponentOf K' (fixSubgroup (MulAut.conj (SymplecticFlag.proj r K x))) →
      ∃ (X : Type) (_inst : Group X) (_ : Finite X), LieFactorData 2 X ∧
        I167CSpFactor p 2 (Nat.card K) K X ∧
        (∃ g : X →* ↥K', Function.Surjective g ∧ g.ker ≤ Subgroup.center X) := by
  subst hx1
  intro K' hK'
  obtain ⟨X, _inst, hfin, ⟨hX, hfac⟩, hf'⟩ :=
    components_of_orbit_family_lieFactor (r := r) 1
      (fun _ : Unit => (⊤ : Subgroup (StatedSp r K)))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (by ext g; simp [Subgroup.mem_centralizer_iff]) (fun _ => HardMathSupport.Solomon.Coordinator.LieComp.tame_top_statedSp hr)
      (fun _ hQ => i167CS_good_sp hKℓ hSL hSp hSp42 hr Subgroup.topEquiv hQ) K' hK'
  exact ⟨X, _inst, hfin, hX, hfac, hf'⟩

private theorem i167CS_lieComps_ne {p r f : ℕ} {K : Type} [Field K] [Finite K] [CharP K 2]
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (hK : Nat.card K = 2 ^ f)
    (hSL : SLFactorFacts) (hSU : SUFactorFacts) (hSp : SpFactorFacts) (hSp42 : SpFourTwoFacts)
    (hr : 1 ≤ r) (hKℓ : ringChar K = 2) (x : StatedSp r K) (hx : x ^ p = 1) (hx1 : x ≠ 1) :
    ∀ K' : Subgroup (StatedProj (StatedSp r K)),
      IsComponentOf K' (fixSubgroup (MulAut.conj (SymplecticFlag.proj r K x))) →
      ∃ (X : Type) (_inst : Group X) (_ : Finite X), LieFactorData 2 X ∧
        I167CSpFactor p 2 (Nat.card K) K X ∧
        (∃ g : X →* ↥K', Function.Surjective g ∧ g.ker ≤ Subgroup.center X) := by
  have := Fintype.ofFinite K
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 2 ≤ 2 ^ f := Nat.prime_two.two_le.trans (Nat.le_self_pow (by omega) 2)
  have hZc : (SymplecticFlag.proj r K).ker ≤ Subgroup.center (StatedSp r K) := by
    rw [SymplecticHigher.ker_proj]
    exact SymplecticHigher.spScalars_le_center
  have hZp : Nat.Coprime (Nat.card (SymplecticFlag.proj r K).ker) p := by
    rw [SymplecticHigher.ker_proj, card_spScalars_eq_gcd K hr]
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left 2 _)
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have ha1 : SymplecticFlag.proj r K x ≠ 1 := fun h =>
    hx1 (CFSG.RankThree.Classical.eq_of_map_eq_of_pow_eq_one_of_coprime (a := 1) (b := 0)
      (SymplecticFlag.proj r K) hZc hZp (by rwa [pow_one]) (by simp) (by rw [h, map_one]))
  have ha : orderOf (SymplecticFlag.proj r K x) = p :=
    orderOf_eq_prime (by rw [← map_pow, hx, map_one]) ha1
  have hxp : orderOf x = p := orderOf_eq_prime hx hx1
  have blocks := (symplectic_cross_prime_primary_centralizer_blocks Nat.prime_two hf hK hp hp2 hp2 hr _ ha).2 x rfl hxp
  have hpK : (p : K) ≠ 0 := fun h => by
    rw [CharP.cast_eq_zero_iff K 2] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hsq := (altPrimaryData_spLin hpK hx).squarefree
  have : Finite (reciprocalOrbits (spEnd x)) :=
    (Set.Finite.image _ (Finset.finite_toSet _)).to_subtype
  obtain ⟨hcomm, -, hjoin⟩ := blocks.directProduct
  intro K' hK'
  obtain ⟨X, _inst, hfin, ⟨hX, hfac⟩, hf'⟩ :=
    components_of_orbit_family_lieFactor x
      (fun O : reciprocalOrbits (spEnd x) => spSupported x (O : Set K[X]))
      (fun i j hij a ha b hb => hcomm i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) a ha b hb)
      hjoin (fun O =>
        CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.quasisimple_or_solvable_spSupported
          hp3 hq hsq blocks O)
      (fun O hQ => by
        obtain ⟨O, h, hh, rfl⟩ := O
        exact i167CS_good_spSupported_of_factor hp3 hK hKℓ hSL hSU hSp hSp42 hq hsq blocks ⟨h, hh⟩ hQ) K' hK'
  exact ⟨X, _inst, hfin, hX, hfac, hf'⟩

theorem i167CS_lieComps (hSL : SLFactorFacts) (hSU : SUFactorFacts) (hSp : SpFactorFacts)
    (hSp42 : SpFourTwoFacts) {p r f : ℕ} {K : Type} [Field K]
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) (hK : Nat.card K = 2 ^ f) (hr : 1 ≤ r)
    (x : StatedSp r K) (hx : x ^ p = 1) :
    ∀ K' : Subgroup (StatedProj (StatedSp r K)),
      IsComponentOf K' (fixSubgroup (MulAut.conj (SymplecticFlag.proj r K x))) →
      ∃ (X : Type) (_inst : Group X) (_ : Finite X), LieFactorData 2 X ∧
        I167CSpFactor p 2 (Nat.card K) K X ∧
        (∃ g : X →* ↥K', Function.Surjective g ∧ g.ker ≤ Subgroup.center X) := by
  classical
  have hq0 : 2 ^ f ≠ 0 := pow_ne_zero f Nat.prime_two.ne_zero
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact hq0)
  have := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ f := by rw [Fintype.card_eq_nat_card, hK]
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := f) hcardK
  have hKℓ : ringChar K = 2 := ringChar.eq K 2
  by_cases hx1 : x = 1
  · exact i167CS_lieComps_one hKℓ hSL hSp hSp42 hr x hx1
  · exact i167CS_lieComps_ne hp hp2 hf hK hSL hSU hSp hSp42 hr hKℓ x hx hx1

end CFSG.LocalAnalysis.GLTheoremA.I167

end
