module

public import CFSG.RankThree.PartTwo.Sec15.Item1424StepsProofCore
public import CFSG.RankThree.PartTwo.Sec15.Item155w2ProofGrow
import CFSG.RankThree.PartTwo.KFacts.K71OddCharArith
import CFSG.RankThree.PartTwo.Sec8.Item8ModelProofL3
import CFSG.RankThree.PartTwo.Sec8.Item8ModelProofOrders
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.Monster.B.Fischer.Fi22Order
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
public import CFSG.RankThree.PartTwo.Census.Suzuki
public import CFSG.RankThree.PartTwo.KFacts.K71IdentSU3
public import CFSG.RankThree.PartTwo.KFacts.K71OddChar
public import CFSG.RankThree.PartTwo.Sec21.Item223CensusResProofCross
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
public import CFSG.RankThree.PartTwo.Sec8.Item8ModelProofTransport
public import CFSG.RankThree.SteinbergR3ELargeReeOrder
public import CFSG.Timmesfeld.Orders.Distinct
public import CFSG.Timmesfeld.Orders.ExceptionalTwisted
public import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.Mathlib.Algebra.Group.Nat.Even
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.Mathlib.Tactic.NormNum.Pow_2
import CFSG.Shared.RankThree.PartTwo.Sec15.Item1424StepsProofCore

public section

section FusExclP


namespace CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclP

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projImage projSU projSL)

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.RankThree.PartTwo.Sec4
open Matrix

section Certs


section KindPSL

open Matrix CFSG.RankThree.PartTwo.Sec8 CFSG.RankThree.PartTwo.KFacts
  CFSG.RankThree.PartTwo.KFacts.OddChar
open CFSG.ClassicalGroups.UnitaryFlag CFSG.Assembly.LowTwoRank
open CFSG.Open (ordA ordTwistedA ordBC ordG2 ordTrialityD4 ordSuzuki ordTwistedF4)

open CFSG.RankThree.PartTwo.Sec8.Item8ModelProof

end KindPSL

private theorem not_inner_aux {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q}
    {K : Type} [Field K] [Finite K] {q : ℕ}
    (hθ : aschbacherSolvableCore 3 Kg = ⊥)
    (e : ↥Kg ≃* projImage (slPi true 3 q K))
    (hx : x ∈ Subgroup.normalizer (Kg : Set Q))
    (hkP : KFacts.InducesKindPSL 3 K Kg x .field) :
    ¬ ∃ y ∈ glPi true 3 q K, ∀ m : projImage (slPi true 3 q K),
        (slAct e ⟨x, hx⟩ m : ProjGenLinGroup (Fin 3) K) =
          ProjGenLinGroup.mk y * m * (ProjGenLinGroup.mk y)⁻¹ := by
  rintro ⟨y, -, hy⟩
  set ψ := pslEquivProjective q K with hψ
  set e' := (thetaBotEquiv hθ).trans (e.trans ψ) with he'
  set α := MulAut.congr ψ (slAct e ⟨x, hx⟩) with hα
  have hind : KFacts.inducedAutHom Kg e' ⟨x, hx⟩ = α :=
    inducedAutHom_thetaBot hθ e ψ ⟨x, hx⟩
  have hcoe : ∀ s : SpecialLinearGroup (Fin 3) K,
      slAct e ⟨x, hx⟩ (slToPsl q K s) = ψ.symm (α (proj 3 K s)) := by
    intro s
    rw [hα, MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply, ← pslEquivProjective_slToPsl (q := q),
      MulEquiv.symm_apply_apply]
  have hα_pt : ∀ s : SpecialLinearGroup (Fin 3) K,
      α (proj 3 K s) = ψ (slAct e ⟨x, hx⟩ (slToPsl q K s)) := by
    intro s
    rw [hcoe s, MulEquiv.apply_symm_apply]
  have hslAct : ∀ s : SpecialLinearGroup (Fin 3) K,
      slAct e ⟨x, hx⟩ (slToPsl q K s) =
        slToPsl q K
          (CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation 3 K y s) := by
    intro s
    apply Subtype.ext
    rw [hy (slToPsl q K s), coe_slToPsl, coe_slToPsl,
      CFSG.ComponentClassification.CatalogueBHigherLinearAction.toGL_slConjugation,
      map_mul, map_mul, map_inv]
  have hαy : α = CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut 3 K y := by
    ext m
    obtain ⟨s, rfl⟩ := CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj_surjective 3 K m
    rw [hα_pt s, hslAct s, pslEquivProjective_slToPsl,
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut_proj]
  have hD : α ∈ CFSG.LocalAnalysis.ComponentInitial.LinearFlag.linearAutGroup 3 K := by
    rw [hαy]
    exact CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut_mem_linearAutGroup y
  obtain ⟨_, hk⟩ := (KFacts.inducesKindPSL_iff Kg le_rfl e' x .field).mp hkP
  have hτ : KFacts.inducedAutHom Kg e' ⟨x, hx⟩ ∈
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.linearAutGroup 3 K := by
    rw [hind]
    exact hD
  have hsep := KFacts.stdPinnedPSL_separated (K := K) (n := 3) le_rfl
  exact hsep.not_mem_inndiag_of_hasKind hk (by decide) (by decide) hτ

theorem not_inner_of_field_plus {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q} {j : ℕ}
    (hjE : Even j) (hj3 : 3 ≤ j) (hθ : aschbacherSolvableCore 3 Kg = ⊥)
    (e : ↥Kg ≃* projImage (slPi true 3 (2 ^ j) (GaloisField 2 j)))
    (hx : x ∈ Subgroup.normalizer (Kg : Set Q)) (_hx3 : x ^ 3 = 1)
    (hkind : KFacts.InducesStdKind Kg x .field) :
    ¬ ∃ y ∈ glPi true 3 (2 ^ j) (GaloisField 2 j),
        ∀ m : projImage (slPi true 3 (2 ^ j) (GaloisField 2 j)),
          (slAct e ⟨x, hx⟩ m : ProjGenLinGroup (Fin 3) (GaloisField 2 j)) =
            ProjGenLinGroup.mk y * m * (ProjGenLinGroup.mk y)⁻¹ := by
  have hφ : Kg ⧸ aschbacherSolvableCore 3 Kg ≃* projSL 3 (GaloisField 2 j) :=
    (thetaBotEquiv hθ).trans ((e.trans (pslEquivProjective (2 ^ j) (GaloisField 2 j))).trans
      (CFSG.RankThree.PartTwo.Sec4.projSLEquivProjectiveSL 3 (GaloisField 2 j)).symm)
  exact not_inner_aux hθ e hx (inducesKindPSL_galoisField hjE hj3 hφ hkind)

end Certs

end CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclP

end FusExclP

section FusExclU


open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.RankThree.PartTwo.KFacts
open CFSG.Assembly.RankThreeEven (projImage projSL projSU)


namespace CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclU

section Helpers

variable {K : Type} [Field K] {p f : ℕ}

theorem slAct_suToPsu_of_inner {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q}
    (e : ↥Kg ≃* projImage (slPi false 3 (p ^ f) K)) (hx : x ∈ Subgroup.normalizer (Kg : Set Q))
    (h : UnitaryFieldData p f K) (A : unitaryIsom3 h)
    (hyinner : ∀ m : projImage (slPi false 3 (p ^ f) K),
      (slAct e ⟨x, hx⟩ m : ProjGenLinGroup (Fin 3) K) =
        ProjGenLinGroup.mk (A : GL (Fin 3) K) * m * (ProjGenLinGroup.mk (A : GL (Fin 3) K))⁻¹)
    (s : unitarySU p f K 3) :
    slAct e ⟨x, hx⟩ (suToPsu p f K s) = suToPsu p f K (suConj h A s) := by
  apply Subtype.ext
  rw [hyinner, coe_suToPsu, coe_suToPsu, coe_suConj]
  simp only [map_mul, map_inv, Subgroup.coe_inv]

theorem congr_psuEquivUnitary_apply (h : UnitaryFieldData p f K)
    (φ : MulAut (projImage (slPi false 3 (p ^ f) K)))
    (m : projImage (slPi false 3 (p ^ f) K)) :
    MulAut.congr (psuEquivUnitary h) φ (psuEquivUnitary h m) = psuEquivUnitary h (φ m) := by
  simp [MulAut.congr_apply]

theorem psuConj_eq_congr_of_inner {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q}
    (e : ↥Kg ≃* projImage (slPi false 3 (p ^ f) K)) (hx : x ∈ Subgroup.normalizer (Kg : Set Q))
    (h : UnitaryFieldData p f K) (A : unitaryIsom3 h)
    (hyinner : ∀ m : projImage (slPi false 3 (p ^ f) K),
      (slAct e ⟨x, hx⟩ m : ProjGenLinGroup (Fin 3) K) =
        ProjGenLinGroup.mk (A : GL (Fin 3) K) * m * (ProjGenLinGroup.mk (A : GL (Fin 3) K))⁻¹) :
    psuConj h A = MulAut.congr (psuEquivUnitary h) (slAct e ⟨x, hx⟩) := by
  ext m
  obtain ⟨s, rfl⟩ := unitaryProj_surjective h 3 m
  rw [psuConj_unitaryProj, ← psuEquivUnitary_suToPsu h s, congr_psuEquivUnitary_apply,
    slAct_suToPsu_of_inner e hx h A hyinner s, psuEquivUnitary_suToPsu]

end Helpers

section Certs


theorem not_inner_of_field_minus {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q} {j : ℕ}
    (hjO : Odd j) (hj3 : 3 ≤ j) (hθ : aschbacherSolvableCore 3 Kg = ⊥)
    (e : ↥Kg ≃* projImage (slPi false 3 (2 ^ j) (GaloisField 2 (2 * j))))
    (hx : x ∈ Subgroup.normalizer (Kg : Set Q)) (_hx3 : x ^ 3 = 1)
    (hkind : KFacts.InducesStdKind Kg x .field) :
    ¬ ∃ y ∈ glPi false 3 (2 ^ j) (GaloisField 2 (2 * j)),
        ∀ m : projImage (slPi false 3 (2 ^ j) (GaloisField 2 (2 * j))),
          (slAct e ⟨x, hx⟩ m : ProjGenLinGroup (Fin 3) (GaloisField 2 (2 * j))) =
            ProjGenLinGroup.mk y * m * (ProjGenLinGroup.mk y)⁻¹ := by
  rintro ⟨y, hy, hyinner⟩
  have hj1 : 1 ≤ j := by omega
  have hU := Sec4.unitaryFieldData_galoisField 2 j hj1
  have hq2 : 2 < 2 ^ j :=
    calc 2 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj3
  have := hU.finite
  have hyU : y ∈ unitaryIsom3 hU := (mem_glPi_false hU).mp hy
  obtain ⟨E, hE⟩ : ∃ E : Kg ⧸ aschbacherSolvableCore 3 Kg ≃* unitaryPSU hU 3,
      E = (thetaBotEquiv hθ).trans (e.trans (psuEquivUnitary hU)) := ⟨_, rfl⟩
  have hind : KFacts.inducedAutHom Kg E ⟨x, hx⟩ =
      MulAut.congr (psuEquivUnitary hU) (slAct e ⟨x, hx⟩) := by
    rw [hE]
    exact inducedAutHom_thetaBot hθ e (psuEquivUnitary hU) ⟨x, hx⟩
  have hD : KFacts.inducedAutHom Kg E ⟨x, hx⟩ ∈ (KFacts.psuConj hU).range := by
    rw [hind]
    exact MonoidHom.mem_range.mpr
      ⟨⟨y, hyU⟩, psuConj_eq_congr_of_inner e hx hU ⟨y, hyU⟩ hyinner⟩
  have hZ : Subgroup.center (Kg ⧸ aschbacherSolvableCore 3 Kg) = ⊥ :=
    center_eq_bot_congr E.symm (KFacts.center_unitaryPSU_three_eq_bot hU hq2)
  have e₁ : Kg ⧸ aschbacherSolvableCore 3 Kg ≃* projSU 3 2 j :=
    E.trans (Sec4.projSUEquivUnitaryPSU 2 j hU).symm
  have hcard := (Nat.card_congr e₁.toEquiv).trans (KFacts.card_projSU_three_two hj1)
  have hodd := KFacts.not_oddCharStdModel_of_mulEquiv_projSU (by omega : 2 ≤ j) e₁
  have key : ∀ k' : KFacts.AutKind, k' ≠ .inner → k' ≠ .diagonal →
      ¬ KFacts.InducesStdKind Kg x k' := by
    intro k' h1 h2 hstd
    rcases KFacts.inducesKindPSU3_or_oddCharStdModel (m := j) hjO hcard hZ hstd with
      ⟨K', _, hK', hq', e_L, hx', hkind'⟩ | hO
    · have h1' : KFacts.inducedAutHom Kg e_L ⟨x, hx'⟩ =
          MulAut.congr (E.symm.trans e_L) (KFacts.inducedAutHom Kg E ⟨x, hx⟩) := by
        ext z
        simp [KFacts.inducedAutHom_apply, MulAut.congr_apply]
      have hD' : KFacts.inducedAutHom Kg e_L ⟨x, hx'⟩ ∈ (KFacts.psuConj hK').range := by
        rw [h1']
        exact Sec21.Item223CensusResProof.congr_mem_psuConj_range_of_eq hK' hU hq'
          (E.symm.trans e_L) hD
      exact (KFacts.stdPinnedPSU3_separated hK').not_mem_inndiag_of_hasKind hkind' h1 h2 hD'
    · exact hodd hO
  exact key .field (by decide) (by decide) hkind

end Certs

end CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclU

end FusExclU

section FusModel


namespace CFSG.RankThree.PartTwo.Sec15.F153L3K.FusModel

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
  CFSG.RankThree.PartTwo.Sec15 CFSG.RankThree.LocalRank
open CFSG.Assembly.RankThreeEven (projImage projSU projSL)


theorem hmodel_of_field {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q}
    (hx : x ∈ Subgroup.normalizer (Kg : Set Q)) {π : Bool} {q : ℕ} {K : Type} [Field K]
    (e : ↥Kg ≃* projImage (slPi π 3 q K)) {g : GL (Fin 3) K} {σ : K ≃+* K}
    (hfld : ∀ (s : GL (Fin 3) K) (hs : s ∈ slPi π 3 q K),
      (slAct e ⟨x, hx⟩ (projOf _ ⟨s, hs⟩) : Matrix.ProjGenLinGroup (Fin 3) K) =
        Matrix.ProjGenLinGroup.mk (g * frobGL σ s * g⁻¹)) :
    ∀ (k k' : ↥Kg) (s : GL (Fin 3) K) (hs : s ∈ slPi π 3 q K),
      e k = projOf _ ⟨s, hs⟩ → x * (k : Q) * x⁻¹ = (k' : Q) →
      ((e k' : projImage (slPi π 3 q K)) : Matrix.ProjGenLinGroup (Fin 3) K) =
        Matrix.ProjGenLinGroup.mk (g * frobGL σ s * g⁻¹) := by
  intro k k' s hs hks hk'
  have h1 : slAct e ⟨x, hx⟩ (e k) = e k' := by
    rw [slAct_apply, MulEquiv.symm_apply_apply]
    congr 1
    exact Subtype.ext ((coe_normalizerMonoidHom ⟨x, hx⟩ k).trans hk')
  rw [← h1, hks]
  exact hfld s hs


section Certs


theorem exists_fieldAct_model {Q : Type} [Group Q] [Finite Q] {Kg : Subgroup Q} {x : Q} {n : ℕ}
    (hn : 1 ≤ n) (hiso : Sec4.IsoLThreePi ↥Kg 2 (3 * n))
    (hx : x ∈ Subgroup.normalizer (Kg : Set Q)) (hx3 : x ^ 3 = 1)
    (hkind : KFacts.InducesStdKind Kg x .field) :
    ∃ (π : Bool) (K : Type) (_ : Field K), PiField π 2 (3 * n) K ∧ ModThree π (2 ^ (3 * n)) ∧
      ∃ e : ↥Kg ≃* projImage (slPi π 3 (2 ^ (3 * n)) K), ∃ f₀ : ℕ, 3 * n = 3 * f₀ ∧
        ∃ σ : K ≃+* K, ((∀ c, σ c = c ^ piCard π (2 ^ f₀)) ∨
            ∀ c, σ c = c ^ (piCard π (2 ^ f₀) ^ 2)) ∧
          ∃ g ∈ glPi π 3 (2 ^ (3 * n)) K,
            ∀ (k k' : ↥Kg) (s : GL (Fin 3) K) (hs : s ∈ slPi π 3 (2 ^ (3 * n)) K),
              e k = projOf _ ⟨s, hs⟩ → x * (k : Q) * x⁻¹ = (k' : Q) →
              ((e k' : projImage (slPi π 3 (2 ^ (3 * n)) K)) :
                Matrix.ProjGenLinGroup (Fin 3) K) =
                Matrix.ProjGenLinGroup.mk (g * frobGL σ s * g⁻¹) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ := Liebeck159.aschbacherSolvableCore_eq_bot_of_isoLThreePi_two hn hiso
  have h3n : 3 ≤ 3 * n := by omega
  have hxN : (⟨x, hx⟩ : Subgroup.normalizer (Kg : Set Q)) ^ 3 = 1 := Subtype.ext hx3
  have hq2 : 2 < 2 ^ (3 * n) :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 3 * n))
  rcases hiso with ⟨hq3, ⟨φ⟩⟩ | ⟨hq3, ⟨φ⟩⟩
  ·
    have hev : Even (3 * n) := even_of_two_pow_mod_three_eq_one hq3
    have hK := Sec13.piField_galoisField 2 (3 * n) (by omega)
    refine ⟨true, GaloisField 2 (3 * n), inferInstance, hK, hq3, ?_⟩
    set e : ↥Kg ≃* projImage (slPi true 3 (2 ^ (3 * n)) (GaloisField 2 (3 * n))) :=
      φ.trans (MulEquiv.subgroupCongr (projSL_eq_projImage _ _)) with he
    rcases pslAct_pgl_or_field hK hq2 hθ e ⟨x, hx⟩ hxN with hin | ⟨-, f₀, hf, σ, hσ, g, hg, hfld⟩
    · exact absurd hin (CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclP.not_inner_of_field_plus hev h3n hθ e hx hx3 hkind)
    · exact ⟨e, f₀, hf, σ, hσ, g, hg, hmodel_of_field hx e hfld⟩
  ·
    have hodd : Odd (3 * n) := odd_of_two_pow_mod_three hq3
    have hK := Sec13.piField_galoisField_two 2 (3 * n) (by omega)
    refine ⟨false, GaloisField 2 (2 * (3 * n)), inferInstance, hK, hq3, ?_⟩
    set e : ↥Kg ≃* projImage (slPi false 3 (2 ^ (3 * n)) (GaloisField 2 (2 * (3 * n)))) :=
      φ.trans (MulEquiv.subgroupCongr (projSU_eq_projImage _ _)) with he
    rcases pslAct_pgl_or_field hK hq2 hθ e ⟨x, hx⟩ hxN with hin | ⟨-, f₀, hf, σ, hσ, g, hg, hfld⟩
    · exact absurd hin (CFSG.RankThree.PartTwo.Sec15.F153L3K.FusExclU.not_inner_of_field_minus hodd h3n hθ e hx hx3 hkind)
    · exact ⟨e, f₀, hf, σ, hσ, g, hg, hmodel_of_field hx e hfld⟩

end Certs

end CFSG.RankThree.PartTwo.Sec15.F153L3K.FusModel

end FusModel

