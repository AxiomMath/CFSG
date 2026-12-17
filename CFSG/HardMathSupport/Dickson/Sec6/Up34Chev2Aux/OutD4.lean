module

public import CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2Aux.ExcOuter
public import CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2Aux.OutTriD4
public import CFSG.HardMathSupport.Dickson.Sec6.I923Fam.D4Aux.Normal
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.HardMathSupport.Dickson.Sec6

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.Assembly.LowTwoRank
  CFSG.HardMathSupport.Lang.D4Three CFSG.HardMathSupport.Lang.E6Descent
  CFSG.ComponentClassification.CatLeaf CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.UniquenessMaximal CFSG.RankThree.PartOne.Sec66T
open CFSG.HardMathSupport.Dickson.Sec6.I923 CFSG.HardMathSupport.Dickson.Sec6.I923.D4Aux
  CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4Aux
open CFSG.HardMathSupport.Lang.E6Descent (twistedEntrywiseAut)
open Up34Chev2

set_option linter.unusedSectionVars false

namespace Up34Chev2

theorem twenty160_lt_triD4Order {Q : ℕ} (hQ : 2 ≤ Q) :
    20160 < Q ^ 12 * (Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 + Q ^ 4 + 1) := by
  have h1 : 4096 ≤ Q ^ 12 :=
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ Q ^ 12 := Nat.pow_le_pow_left hQ 12
  have h2 : 4 ≤ Q ^ 2 :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h3 : 64 ≤ Q ^ 6 :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ Q ^ 6 := Nat.pow_le_pow_left hQ 6
  calc 20160 < 4096 * 3 * 63 * 1 := by norm_num
    _ ≤ Q ^ 12 * (Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 + Q ^ 4 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)) (by omega)

section D4


theorem noL34Layer_entrywiseAdjointAut_D4 {d : ℕ} (hd : 1 ≤ d) {K : Type} [Field K] [Finite K]
    (σ : K ≃+* K) (hk : Nat.card (fixSubfield σ) = 2 ^ d) :
    NoL34Layer (entrywiseAdjointAut Tag.D4 σ) := by
  have : Finite ↥(fixSubfield σ) := Subtype.finite
  obtain ⟨hs, hnab⟩ := MovingAround.Inputs141d.isSimpleGroup_adjointGroup_D4' (fixSubfield σ)
  exact noL34Layer_entrywise σ hs hnab fun h =>
    not_isLThreeFour_of_lieModel_two (lieModel_adjointD4 Nat.prime_two hd (fixSubfield σ) hk)
      (by decide) h

theorem noL34Layer_twistedEntrywiseAut_D4_one {d : ℕ} (hd : 1 ≤ d) {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ d) ^ 3) (r : ℕ) (hr : r = 1 ∨ r = 2) (σ : K ≃+* K)
    (hσ : ∀ c, σ c = c ^ ((2 ^ d) ^ r)) :
    NoL34Layer (twistedEntrywiseAut TwistTag.D4 1 σ) := by
  classical
  have := finite_adjointD4 K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two (k := d * 3) (by omega) (by rw [hK, pow_mul])
  have : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  obtain ⟨-, -, htw, hs, hnab⟩ := triality_both_field_orientations_simple_full_ambient_fixed_group
    2 d Nat.prime_two hd K hK (AlgebraicClosure K) r hr σ.toRingHom hσ
    (iterateFrobenius (AlgebraicClosure K) 2 d) (fun c => iterateFrobenius_def _ _ _)
  have hcard := (triality_both_orientations_exact_finite_order 2 d Nat.prime_two hd K hK r hr
    σ.toRingHom hσ).1
  have := hs
  let e : ↥(fixSubgroup (twistedEntrywiseAut TwistTag.D4 1 σ)) ≃*
      graphFixedRootGroup TwistTag.D4 K σ.toRingHom :=
    (CFSG.HardMathSupport.Lang.E6Descent.fixedSubgroupTwistedEntrywiseAutOneEquiv
      TwistTag.D4 σ).trans (MulEquiv.subgroupCongr htw)
  refine noL34Layer_of_fixed_equiv _ e hs hnab fun hT => ?_
  have h1 := card_eq_of_isLThreeFour hT
  rw [hcard] at h1
  have h2 : 2 ≤ 2 ^ d :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h3 := twenty160_lt_triD4Order h2
  have h4 : ((2 ^ d) ^ 2 - 1) * ((2 ^ d) ^ 6 - 1) * ((2 ^ d) ^ 8 + (2 ^ d) ^ 4 + 1) =
      ((2 ^ d) ^ 2 - 1) * ((2 ^ d) ^ 6 - 1) * ((2 ^ d) ^ 8 + (2 ^ d) ^ 4 + 1) := rfl
  generalize 2 ^ d = Q at h1 h3
  nlinarith

theorem noL34Layer_twistedEntrywiseAut_D4 {d : ℕ} (hd : 1 ≤ d) {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ d) ^ 3) (T : K ≃+* K) (hT : ∀ c, T c = c ^ (2 ^ d)) (j : ℤ)
    (hj : j = 1 ∨ j = 2) : NoL34Layer (twistedEntrywiseAut TwistTag.D4 j T) := by
  rcases hj with rfl | rfl
  · exact noL34Layer_twistedEntrywiseAut_D4_one hd hK 1 (Or.inl rfl) T (by simpa using hT)
  · have hT3 := ringEquiv_cube_apply_eq hK hT
    have hTinv : ∀ c, T⁻¹ c = c ^ ((2 ^ d) ^ 2) := by
      intro c
      have h1 : T⁻¹ (T (T (T c))) = T (T c) := RingEquiv.symm_apply_apply T _
      rw [hT3] at h1
      rw [h1, hT, hT, ← pow_mul, sq]
    exact noL34Layer_of_fix_eq
      (CFSG.HardMathSupport.Lang.E6Descent.fixedSubgroup_twistedEntrywiseAut_D4_two T)
      (noL34Layer_twistedEntrywiseAut_D4_one hd hK 2 (Or.inr rfl) T⁻¹ hTinv)

theorem noL34Layer_of_fieldType {f : ℕ} (hf : 1 ≤ f)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2 ^ f)
    (α : MulAut (adjointGroup Tag.D4 K)) (hα3 : α ^ 3 = 1) (g : adjointGroup Tag.D4 K)
    (a : Fin Tag.D4.rank → Kˣ) (σ : K ≃+* K) (hσ3 : σ ^ 3 = 1) (hσ1 : σ ≠ 1)
    (hαeq : α = MulAut.conj g * (exactNormalAut Tag.D4 K a σ 0 * d4Graph K 0)) :
    NoL34Layer α := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two hf hK
  obtain ⟨d, T, hd0, hdf, hT, hT3, hσT⟩ := exists_frobenius_of_cube Nat.prime_two hf K hK σ hσ3 hσ1
  rw [LocalTwoBalance.Cross.d4Graph_zero_f, mul_one] at hαeq
  have hK4 : 4 ≤ Nat.card K := by
    rw [hK]
    exact four_le_pow_of_two_le Nat.prime_two (by omega)
  have hKd : Nat.card K = (2 ^ d) ^ 3 := by rw [hK, ← pow_mul, hdf]
  have hfix : Nat.card (fixSubfield T) = 2 ^ d :=
    CFSG.RankThree.PartOne.KGD.card_fixSubfield_cube Nat.prime_two hd0 hKd T hT
  have hfield : NoL34Layer (entrywiseAdjointAut Tag.D4 T) :=
    noL34Layer_entrywiseAdjointAut_D4 hd0 T hfix
  have hconj : ∀ (β : MulAut (adjointGroup Tag.D4 K)) (g' : adjointGroup Tag.D4 K)
      (a' : Fin Tag.D4.rank → Kˣ), β = MulAut.conj g' * exactNormalAut Tag.D4 K a' T 0 →
      β ^ 3 = 1 → NoL34Layer β := by
    intro β g' a' hβ hβ3
    obtain ⟨ψ, hψ⟩ := exists_conj_eq_entrywiseAdjointAut_D4 hK hK4 hd0 hdf T hT g' a' β hβ hβ3
    exact noL34Layer_of_conj ψ β (hψ ▸ hfield)
  rcases hσT with hσ | hσ
  · rw [hσ] at hαeq
    exact hconj α g a hαeq hα3
  · obtain ⟨g', a', hα2⟩ := sq_conj_mul_exactNormalAut g a σ
    have hσ2 : σ ^ 2 = T := by
      rw [hσ, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hT3, one_mul]
    rw [hσ2, ← hαeq] at hα2
    have hα23 : (α ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα3, one_pow]
    have hα22 : (α ^ 2) ^ 2 = α := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hα3, one_mul]
    have hfixeq : fixSubgroup α = fixSubgroup (α ^ 2) := fixedSubgroup_pow_eq hα22
    exact noL34Layer_of_fix_eq hfixeq (hconj (α ^ 2) g' a' hα2 hα23)

theorem noL34Layer_of_graphFieldType {f : ℕ} (hf : 1 ≤ f)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2 ^ f)
    (α : MulAut (adjointGroup Tag.D4 K)) (hα3 : α ^ 3 = 1) (g : adjointGroup Tag.D4 K)
    (a : Fin Tag.D4.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ) (hε : ε < 3) (hε0 : ε ≠ 0)
    (hσ3 : σ ^ 3 = 1) (hσ1 : σ ≠ 1)
    (hαeq : α = MulAut.conj g * (exactNormalAut Tag.D4 K a σ 0 * d4Graph K ε)) :
    NoL34Layer α := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two hf hK
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf σ = 3 := orderOf_eq_prime hσ3 hσ1
  obtain ⟨e, T, he, hef, hT, hσT⟩ := exists_frobenius_eq_or_inv_of_orderOf_three Nat.prime_two hf K
    hK σ hord
  have hK4 : 4 ≤ Nat.card K := by
    rw [hK]
    exact four_le_pow_of_two_le Nat.prime_two (by omega)
  have hKe : Nat.card K = (2 ^ e) ^ 3 := by rw [hK, ← pow_mul, hef]
  have hε' : ε = 1 ∨ ε = 2 := by omega
  rcases hσT with hσ | hσ
  · rw [hσ] at hαeq
    obtain ⟨ψ, hψ⟩ :=
      exists_conj_eq_twistedEntrywiseAut_of_normalForm K hK hK4 he hef T hT α hα3 g a ε hαeq
    refine noL34Layer_of_conj ψ α ?_
    rw [hψ]
    exact noL34Layer_twistedEntrywiseAut_D4 he hKe T hT (ε : ℤ) (by omega)
  · rw [hσ] at hαeq
    obtain ⟨ψ, hψ⟩ := exists_conj_inv_eq_twistedEntrywiseAut_of_normalForm K hK hK4 he hef T T⁻¹
      hT (mul_inv_cancel T) α hα3 g a ε hαeq
    have hshift : twistedEntrywiseAut TwistTag.D4 (-(ε : ℤ)) T =
        twistedEntrywiseAut TwistTag.D4 (3 - (ε : ℤ)) T := by
      have h := twistedEntrywiseAut_add_mul_order TwistTag.D4 (-(ε : ℤ)) 1 T
      rw [show -(ε : ℤ) + 1 * ((TwistTag.D4.order : ℕ) : ℤ) = 3 - (ε : ℤ) by
        change -(ε : ℤ) + 1 * 3 = _
        ring] at h
      exact h.symm
    have hinv : NoL34Layer α⁻¹ := by
      refine noL34Layer_of_conj ψ α⁻¹ ?_
      rw [hψ, hshift]
      exact noL34Layer_twistedEntrywiseAut_D4 he hKe T hT (3 - (ε : ℤ)) (by omega)
    exact (noL34Layer_inv_iff α).1 hinv

theorem noL34Layer_of_graphType {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ f) (α : MulAut (adjointGroup Tag.D4 K)) (hα3 : α ^ 3 = 1)
    (g : adjointGroup Tag.D4 K) (a : Fin Tag.D4.rank → Kˣ) {ε : ℕ} (hε : ε = 1 ∨ ε = 2)
    (hαeq : α = MulAut.conj g * (exactNormalAut Tag.D4 K a 1 0 * d4Graph K ε)) :
    f = 2 ∨ NoL34Layer α := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K₃, _, _, Fr, hK₃, hFr, φ, hφ3, hφout, ⟨e⟩⟩ :=
    CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.D4Dual.exists_dual_fixEquiv hf K hK α
      hα3 g a hε hαeq
  have := Bal207.Fam3D42.finite_graphFixedRootGroup Fr
  rcases noL34Layer_three_D4_outer_two hf hK₃ Fr hFr φ hφ3 hφout with h2 | hno
  · exact Or.inl h2
  · exact Or.inr (noL34Layer_of_fixEquiv e hno)

theorem noL34Layer_adjointD4_outer {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ f) (α : MulAut (adjointGroup Tag.D4 K)) (hα3 : α ^ 3 = 1)
    (hα : α ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner (adjointGroup Tag.D4 K)) :
    f = 2 ∨ NoL34Layer α := by
  obtain ⟨g, a, σ, ε, hε, hαeq, hσ3, hcase⟩ := outer_cube_normal_form_cases α hα3 hα
  rcases hcase with ⟨hε0, hσ1⟩ | ⟨hε0, hσ1⟩ | ⟨hε0, hσ1⟩
  · subst hε0
    exact Or.inr (noL34Layer_of_fieldType hf K hK α hα3 g a σ hσ3 hσ1 hαeq)
  · exact Or.inr (noL34Layer_of_graphFieldType hf K hK α hα3 g a σ ε hε hε0 hσ3 hσ1 hαeq)
  · subst hσ1
    exact noL34Layer_of_graphType hf K hK α hα3 g a (by omega) hαeq

end D4

end Up34Chev2

section Family


theorem up34C2Out_d4 : Up34Chev2Out FamD4 := by
  intro S _ _ hs hnab ⟨d, hv⟩ hF hc ⟨e⟩ α hα hp
  cases d with
  | D r q =>
    have hq2 : q.p = 2 := hc
    have hr4 : r = 4 := hF
    subst hr4
    have hm := blueprintLieModel_D 4 q hv e
    have hC : StatedClassicalModel S .POmegaPlus 4 q.p q.exponent :=
      (lieModel_classical_iff (by decide)).mp hm
    obtain ⟨-, K, _, _, hK, ⟨e0⟩⟩ := hC
    rw [hq2] at hK
    obtain ⟨e'⟩ :=
      CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.nonempty_statedProj_equiv_adjointGroup K
    let E : S ≃* adjointGroup Tag.D4 K := e0.trans e'
    have := finite_adjointD4 K
    have hα3 : MulAut.congr E α ^ 3 = 1 := by rw [← map_pow, ((up34Pumpup_iff α).1 hp).1, map_one]
    have hαi : MulAut.congr E α ∉
        CFSG.ComponentClassification.OuterAutomorphisms.inner (adjointGroup Tag.D4 K) := by
      rintro ⟨c, hc'⟩
      apply hα
      refine ⟨E.symm c, (MulAut.congr E).injective ?_⟩
      rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj, MulEquiv.apply_symm_apply]
      exact hc'
    rcases noL34Layer_adjointD4_outer q.exponent_pos K hK _ hα3 hαi with h2 | hno
    · exact Or.inr (Or.inr ⟨rfl, hq2, h2⟩)
    · exact absurd (noL34Layer_congr E hno) ((up34Pumpup_iff α).1 hp).2.2
  | _ => exact hF.elim

end Family

end CFSG.HardMathSupport.Dickson.Sec6
