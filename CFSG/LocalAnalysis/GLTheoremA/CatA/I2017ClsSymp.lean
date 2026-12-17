module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I2017ClsInn
import CFSG.LocalAnalysis.GLTheoremA.CatA.T1428CensusLinearTransport
import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieCompIdxSymplectic
import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieCompAlgCore
import CFSG.GroupTheory.CenterlessInnerCentralizer
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.SpecificGroups.ZGroup
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatC.KD264LieCompAlgCore

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I2017Cls

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.ComponentClassification.OuterAutomorphisms (innAutDerived)

section Generic

variable {G : Type*} [Group G]

end Generic

private abbrev PerfNotA8 (X : Type) (inst : Group X) : Prop :=
  letI := inst
  commutator X = ⊤ ∧ IsEmpty ((X ⧸ Subgroup.center X) ≃* ↥(alternatingGroup (Fin 8)))

variable {r : ℕ} {K : Type} [Field K]

private theorem isLieFactorOf_of_card_lt [Finite K] {A : Subgroup (StatedSp r K)}
    (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) (hA : Nat.card A < 20160) :
    IsLieFactorOf PerfNotA8 ⁅A, A⁆ := by
  refine ⟨↥⁅A, A⁆, inferInstance, inferInstance, ⁅A, A⁆.subtype, Subtype.val_injective,
    Subgroup.range_subtype _, Group.isPerfect_def.mp hQ.1, ⟨fun e => ?_⟩⟩
  have h1 := Nat.card_congr e.toEquiv
  rw [card_alt8] at h1
  have h2 : Nat.card (↥⁅A, A⁆ ⧸ Subgroup.center ↥⁅A, A⁆) ≤ Nat.card ↥⁅A, A⁆ :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _)
  have h3 : Nat.card ↥⁅A, A⁆ ≤ Nat.card A := Subgroup.card_le_of_le (Subgroup.commutator_le_self A)
  omega

private theorem sp_good [Finite K] (hK : Nat.card K = 2) {A : Subgroup (StatedSp r K)} {s : ℕ}
    (φ : A ≃* StatedSp s K) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    IsLieFactorOf PerfNotA8 ⁅A, A⁆ := by
  classical
  have := Fintype.ofFinite K
  have hcardSp := SymplecticFlag.card_statedSp (K := K) s
  rw [hK] at hcardSp
  by_cases hs : s ≤ 2
  · refine isLieFactorOf_of_card_lt hQ ?_
    rw [Nat.card_congr φ.toEquiv, hcardSp]
    interval_cases s <;> decide
  · have hs3 : 3 ≤ s := by omega
    have hcK : Fintype.card K = 2 := by rw [Fintype.card_eq_nat_card, hK]
    have hne : (s, Fintype.card K) ≠ (2, 2) := by
      rw [hcK]
      intro h
      have h1 := congrArg Prod.fst h
      simp only at h1
      omega
    have hX := spFactorFacts_holds K s (by omega) hne
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP K 2 := charP_of_card_eq_prime_pow (f := 1) (by rw [hcK]; norm_num)
    have hZ : Subgroup.center ↥(StatedSp s K) = ⊥ := by
      rw [CFSG.LieType.Universal.Symplectic.center_eq,
        CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot]
    have hθ : (MonoidHom.id ↥(StatedSp s K)).range = commutator ↥(StatedSp s K) := by
      rw [MonoidHom.range_eq_top.2 Function.surjective_id, hX.perfect]
    refine ⟨↥(StatedSp s K), inferInstance, inferInstance,
      A.subtype.comp (φ.symm.toMonoidHom.comp (MonoidHom.id _)),
      Subtype.val_injective.comp (φ.symm.injective.comp Function.injective_id),
      HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ _ hθ, hX.perfect, ⟨fun e => ?_⟩⟩
    have hsplit := KD264Lie.card_eq_card_centerQuotient_mul_card_center_of_surjective hX.perfect
      (MonoidHom.id _) Function.surjective_id (ker_id_le_center _)
    rw [Nat.card_congr e.toEquiv, card_alt8, hZ, Subgroup.card_bot, mul_one,
      hcardSp] at hsplit
    have hdvd : 2 ^ (s ^ 2) ∣ 20160 := ⟨_, hsplit.symm⟩
    have h6 := two_pow_dvd_20160 hdvd
    have h9 : 3 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs3 2
    exact absurd (h9.trans h6) (by norm_num)

private theorem gl_good {E : Type} [Field E] [Fintype E] {e : ℕ} (he : 2 ≤ e)
    (hE : Fintype.card E = 2 ^ e) {m : ℕ} {A : Subgroup (StatedSp r K)}
    (φ : A ≃* Matrix.GeneralLinearGroup (Fin m) E) (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) :
    IsLieFactorOf PerfNotA8 ⁅A, A⁆ := by
  classical
  have hm : 2 ≤ m := by
    by_contra hlt
    have := lieSEightSp_isSolvable_gl_of_le_one (E := E) (not_le.1 hlt |> Nat.lt_succ_iff.1)
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  have h4 : 4 ≤ Fintype.card E := by
    rw [hE]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hX := slFactorFacts_holds E m hm (fun _ => h4)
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
  exact ⟨Matrix.SpecialLinearGroup (Fin m) E, inferInstance, inferInstance,
    A.subtype.comp (φ.symm.toMonoidHom.comp θ),
    Subtype.val_injective.comp (φ.symm.injective.comp Matrix.SpecialLinearGroup.toGL_injective),
    HardMathSupport.Solomon.Coordinator.LieComp.range_comp_eq_commutator φ θ hθ, hX.perfect,
    ⟨fun e' => sl_not_alt_eight hm he hE (MonoidHom.id _) Function.surjective_id
      (ker_id_le_center _) e'⟩⟩

open CFSG.RankThree.CentralLift CFSG.RankThree.Classical CFSG.ClassicalGroups.UnitaryFlag in
private theorem gu_good [Finite K] {g : ℕ} {E : Type} [Field E] (hE : UnitaryFieldData 2 g E)
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {Hf : V →ₛₗ[hE.bar] V →ₗ[E] E} (hHf : Hf.IsSymm) (hHfl : Hf.SeparatingLeft) {m : ℕ}
    (b : Module.Basis (Fin m) E V) (hb : ∀ i j, Hf (b i) (b j) = if i = j then 1 else 0)
    {A : Subgroup (StatedSp r K)} (φ : A ≃* sesqUnitaryGroup Hf)
    (hQ : CFSG.IsQuasisimple ↥⁅A, A⁆) : IsLieFactorOf PerfNotA8 ⁅A, A⁆ := by
  classical
  have hfin : Module.finrank E V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have := hE.finite
  have := Fintype.ofFinite E
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := hE.charP
  have hg : 1 ≤ g := hE.one_le
  have hEcard : Fintype.card E = (2 ^ g) ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_eq_sq
  have : Finite ↥hE.fixedField := inferInstance
  have : Fintype ↥hE.fixedField := Fintype.ofFinite _
  have hFcard : Fintype.card ↥hE.fixedField = 2 ^ g := by
    rw [Fintype.card_eq_nat_card]
    exact hE.card_fixedField
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hsolv : Group.IsSolvable ↥(sesqUnitaryGroup Hf) := by
      refine Group.isSolvable_of_comm fun a b => Subtype.ext (Units.ext ?_)
      have := (CFSG.RankThree.PartOne.KCUnitary.End_commute_of_finrank_le_one (E := E) (W := V)
        (by omega) ((a : LinearMap.GeneralLinearGroup E V) : Module.End E V)
        ((b : LinearMap.GeneralLinearGroup E V) : Module.End E V)).eq
      simpa [Subgroup.coe_mul, Units.val_mul] using this
    exact HardMathSupport.Solomon.Coordinator.LieComp.not_isSolvable_of_isQuasisimple_commutator hQ
      (Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective)
  by_cases hsmall : m ≤ 3 ∧ 2 ^ g = 2
  ·
    obtain ⟨hm3, hq⟩ := hsmall
    obtain ⟨hcard, -⟩ := CFSG.LinearGroups.unitary_full_group_order hE hHf hHfl hfin (by omega)
    have hA : Nat.card A < 20160 := by
      rw [Nat.card_congr φ.toEquiv]
      rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
      · rw [hq] at hcard
        have e : ((2 : ℕ) : ℤ) ^ (2 * (2 - 1) / 2) *
            ∏ i ∈ Finset.Icc 1 2, (((2 : ℕ) : ℤ) ^ i - (-1) ^ i) = 18 := by decide +kernel
        have h18 : Nat.card ↥(sesqUnitaryGroup Hf) = 18 := by exact_mod_cast hcard.trans e
        omega
      · rw [hq] at hcard
        have e : ((2 : ℕ) : ℤ) ^ (3 * (3 - 1) / 2) *
            ∏ i ∈ Finset.Icc 1 3, (((2 : ℕ) : ℤ) ^ i - (-1) ^ i) = 648 := by decide +kernel
        have h648 : Nat.card ↥(sesqUnitaryGroup Hf) = 648 := by exact_mod_cast hcard.trans e
        omega
    exact isLieFactorOf_of_card_lt hQ hA
  · rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    ·
      have hg2 : 2 ≤ g := by
        by_contra hlt
        apply hsmall
        refine ⟨by omega, ?_⟩
        rw [show g = 1 by omega]
        norm_num
      have hq4 : 4 ≤ 2 ^ g := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg2
      obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_SL2 hE hHf hHfl hfin
      have hX := slFactorFacts_holds ↥hE.fixedField 2 le_rfl (fun _ => by rw [hFcard]; exact hq4)
      obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ
        hX.perfect e
      exact ⟨Matrix.SpecialLinearGroup (Fin 2) ↥hE.fixedField, inferInstance, inferInstance, ψ,
        hψi, hψ, hX.perfect, ⟨fun e' => sl_not_alt_eight le_rfl hg2 hFcard (MonoidHom.id _)
          Function.surjective_id (ker_id_le_center _) e'⟩⟩
    ·
      have hnq : (m, 2 ^ g) ≠ (3, 2) := by
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        exact hsmall ⟨by omega, h2⟩
      have hX := suFactorFacts_holds E m (2 ^ g) hEcard hm3 hnq
      obtain ⟨e⟩ := nonempty_sesqSpecialUnitaryGroup_mulEquiv_gramSU hE b
        (G := (1 : Matrix (Fin m) (Fin m) E)) (fun i j => by rw [hb i j, Matrix.one_apply])
      have hSUeq : StatedSU m (2 ^ g) E = gramSU hE (1 : Matrix (Fin m) (Fin m) E) :=
        unitarySU_eq_gramSU hE m
      let e' : ↥(sesqSpecialUnitaryGroup Hf) ≃* ↥(StatedSU m (2 ^ g) E) :=
        e.trans (MulEquiv.subgroupCongr hSUeq.symm)
      obtain ⟨ψ, hψi, hψ⟩ := HardMathSupport.Solomon.Coordinator.LieComp.exists_range_of_special_equiv hE hHf hHfl (by omega) φ
        hX.perfect e'
      exact ⟨↥(StatedSU m (2 ^ g) E), inferInstance, inferInstance, ψ, hψi, hψ, hX.perfect,
        ⟨fun e'' => su_not_alt_eight rfl hm3 hg hnq hEcard (MonoidHom.id _)
          Function.surjective_id (ker_id_le_center _) e''⟩⟩

section Blocks

open Polynomial CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCPrimary
  CFSG.RankThree.PartOne.KCSpIsotypic
open CFSG.RankThree.PartOne.KCOrthogonal (reciprocalPolynomial)

private theorem orbit_good [Finite K] (hK : Nat.card K = 2) {x : StatedSp r K}
    {a : StatedProj (StatedSp r K)} (blocks : SpPrimaryBlocks 2 1 3 x a)
    (h : primaryFactors (spEnd x))
    (hQ : CFSG.IsQuasisimple ↥⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆) :
    IsLieFactorOf PerfNotA8 ⁅spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])},
      spSupported x {(h : K[X]), reciprocalPolynomial (h : K[X])}⁆ := by
  by_cases hself : reciprocalPolynomial (h : K[X]) = h
  · have hO : ({(h : K[X]), reciprocalPolynomial (h : K[X])} : Set K[X]) = {(h : K[X])} := by
      rw [hself, Set.pair_eq_singleton]
    rw [hO] at hQ ⊢
    by_cases h1 : (h : K[X]) = X - 1
    · obtain ⟨h0, hm⟩ := h
      change h0 = X - 1 at h1
      subst h1
      obtain ⟨φ, -⟩ := blocks.fixedFactor hm
      obtain ⟨s, -, ⟨e⟩⟩ := exists_mulEquiv_sesqUnitaryGroup_statedSp
        (B := (spForm r K).restrict (primaryComponent (spEnd x) (X - 1)))
        (fun v => spForm_isAlt (v : Fin r ⊕ Fin r → K)) blocks.fixed_nondegenerate
      exact sp_good hK (φ.trans e) hQ
    · obtain ⟨d, -, -, σ, -, -, -, -, -, hE, -, Hf, hHf, hHfl, -, ⟨e, he⟩, φ, -⟩ :=
        (blocks.selfDual h h1 hself).exists_half
      exact gu_good hE hHf hHfl e he φ hQ
  · have hP := blocks.paired h (fun e => hself e.symm)
    obtain ⟨φ⟩ := hP.matrixFactor
    have : Finite (AdjoinRoot (h : K[X])) := Module.finite_of_finite K
    have := Fintype.ofFinite (AdjoinRoot (h : K[X]))
    have hdeg : 1 ≤ (h : K[X]).natDegree :=
      Irreducible.natDegree_pos (irreducible_of_mem_primaryFactors h.2)
    have hEc : Fintype.card (AdjoinRoot (h : K[X])) = 2 ^ (h : K[X]).natDegree := by
      rw [Fintype.card_eq_nat_card, hP.card_field, pow_one]
    have he2 : 2 ≤ (h : K[X]).natDegree := by
      by_contra hlt
      have h1 : (h : K[X]).natDegree = 1 := by omega
      have h3 := hP.dvd
      rw [h1] at h3
      norm_num at h3
    exact gl_good he2 hEc φ hQ

private theorem false_of_component_conj_sp [Finite K] (hK : Nat.card K = 2) (hr : 1 ≤ r)
    (x : StatedSp r K) (hx : x ^ 3 = 1) (hx1 : SymplecticFlag.proj r K x ≠ 1)
    (J : Subgroup (StatedProj (StatedSp r K)))
    (hJ : IsComponentOf J (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
      (MulAut.conj (SymplecticFlag.proj r K x))))
    (eJ : ↥J ⧸ Subgroup.center ↥J ≃* ↥(alternatingGroup (Fin 8))) : False := by
  classical
  have := Fintype.ofFinite K
  have hK2 : Nat.card K = 2 ^ 1 := by rw [hK]; norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP K 2 :=
    charP_of_card_eq_prime_pow (f := 1) (by rw [Fintype.card_eq_nat_card, hK2])
  have ha : orderOf (SymplecticFlag.proj r K x) = 3 :=
    orderOf_eq_prime (by rw [← map_pow, hx, map_one]) hx1
  have hxp : orderOf x = 3 := orderOf_eq_prime hx (fun h => hx1 (by rw [h, map_one]))
  have blocks := (symplectic_cross_prime_primary_centralizer_blocks Nat.prime_two le_rfl hK2
    Nat.prime_three (by norm_num) (by norm_num) hr _ ha).2 x rfl hxp
  have hpK : ((3 : ℕ) : K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff K 2] at h
    norm_num at h
  have hsq := (altPrimaryData_spLin (p := 3) hpK hx).squarefree
  have : Finite (reciprocalOrbits (spEnd x)) :=
    (Set.Finite.image _ (Finset.finite_toSet _)).to_subtype
  obtain ⟨hcomm, -, hjoin⟩ := blocks.directProduct
  obtain ⟨X, inst, -, ⟨hXp, hXe⟩, f, hf, hfk⟩ :=
    components_of_orbit_family_lieFactor (P := PerfNotA8) x
      (fun O : reciprocalOrbits (spEnd x) => spSupported x (O : Set K[X]))
      (fun i j hij a ha b hb => hcomm i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) a ha b hb)
      hjoin (fun O => CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.quasisimple_or_solvable_spSupported
        (by norm_num) (by norm_num) hsq blocks O)
      (fun O hQ => by
        obtain ⟨O, h, hh, rfl⟩ := O
        exact orbit_good hK blocks ⟨h, hh⟩ hQ) J hJ
  obtain ⟨e⟩ := nonempty_centralQuotient_mulEquiv hXp f hf hfk
  exact hXe.false (e.trans eJ)

end Blocks

theorem sympTwoNoA8_holds : SympTwoNoA8 := by
  intro n d hd _ _ β hmem hβ3 hβ1 hA8
  classical
  have hS : KD264Lie.isSymplecticIdx d.1 := by
    rw [hd]
    exact Or.inr rfl
  obtain ⟨r, hr, hne, hcard, ⟨eP⟩⟩ := KD264Lie.exists_mulEquiv_statedProj_of_isSymplecticIdx hS
  have : Finite ↥d.fixedField := TauCeti.ValidLieTypeIndex.instFiniteSubtypeClosureMemSubfieldFixedField d
  have hfs : KD264Lie.fieldSize d.1 = 2 := by
    rw [hd]
    show gfTwoPP.card = 2
    rw [TauCeti.PrimePower.card_def]
    rfl
  have hK : Nat.card ↥d.fixedField = 2 := hcard.trans hfs
  have hr2 : r ≠ 2 := fun h => hne ⟨h, hfs⟩
  let θ : (TauCeti.CFSGIndex.lie d).Group ≃* StatedProj (StatedSp r ↥d.fixedField) := eP.symm
  let β' : MulAut (StatedProj (StatedSp r ↥d.fixedField)) := θ.symm.trans (β.trans θ)
  have hβ'mem : β' ∈ innAutDerived (StatedProj (StatedSp r ↥d.fixedField)) :=
    (CFSG.ComponentClassification.OuterAutomorphisms.mem_innAutDerived_congr θ).2 hmem
  have hβ'3 : β' ^ 3 = 1 := by
    have h3 := map_pow (MulAut.congr θ) β 3
    rw [hβ3, map_one] at h3
    exact h3.symm
  have hβ'1 : β' ≠ 1 := by
    intro h1
    apply hβ1
    exact (MulAut.congr θ).injective (by rw [map_one]; exact h1)
  obtain ⟨t, ht⟩ := KD264Lie.mem_inner_of_mem_innAutDerived_statedSp (f := 1) Nat.prime_three
    (by norm_num) Nat.prime_two le_rfl (by rw [hK]; norm_num) hr (fun h => hr2 h.1) hβ'mem hβ'3
  have hZ : Subgroup.center (StatedProj (StatedSp r ↥d.fixedField)) = ⊥ := by
    obtain ⟨hsimple, hperf⟩ :=
      CFSG.RankThree.PartOne.KCSpComm.simple_perfect_statedProj (k := ↥d.fixedField) hr
        (fun h => hr2 h.1)
    have := hsimple
    have hnc : ∃ u v : StatedProj (StatedSp r ↥d.fixedField), u * v ≠ v * u := by
      by_contra h
      push Not at h
      exact Group.IsPerfect.not_isMulCommutative _ ⟨⟨fun u v => h u v⟩⟩
    exact CFSG.HardMathSupport.Solomon.Coordinator.b3Lie_center_eq_bot hnc
  have ht3 : t ^ 3 = 1 :=
    conj_injective_of_center_bot hZ (by rw [map_pow, ht, hβ'3, map_one])
  obtain ⟨x, hx, hx3⟩ :=
    CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.exists_proj_eq_pow_eq_one_sp
      (r := r) (K := ↥d.fixedField) (by omega) Nat.prime_three (by norm_num) ht3
  have hβeq : β' = MulAut.conj (SymplecticFlag.proj r ↥d.fixedField x) := by rw [← ht, ← hx]
  have hx1 : SymplecticFlag.proj r ↥d.fixedField x ≠ 1 := by
    intro h1
    apply hβ'1
    rw [hβeq, h1, map_one]
  obtain ⟨J, -, hJc, ⟨eJ⟩⟩ := hA8
  have hfix := CFSG.LocalAnalysis.GLTheoremA.map_fixSubgroup θ β
  have hJ' : IsComponentOf (J.map θ.toMonoidHom)
      (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (MulAut.conj (SymplecticFlag.proj r ↥d.fixedField x))) := by
    have h1 := CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map θ hJc
    rw [← hβeq]
    exact hfix ▸ h1
  have eJK : ↥J ≃* ↥(J.map θ.toMonoidHom) := J.equivMapOfInjective θ.toMonoidHom θ.injective
  have eJ' : ↥(J.map θ.toMonoidHom) ⧸ Subgroup.center ↥(J.map θ.toMonoidHom) ≃*
      ↥(alternatingGroup (Fin 8)) :=
    (QuotientGroup.congr _ _ eJK (Subgroup.map_center_eq eJK)).symm.trans eJ
  exact false_of_component_conj_sp hK (by omega) x hx3 hx1 _ hJ' eJ'

end CFSG.LocalAnalysis.GLTheoremA.I2017Cls

end
