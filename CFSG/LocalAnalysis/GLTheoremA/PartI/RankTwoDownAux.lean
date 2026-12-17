module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.Transfer
import CFSG.GroupTheory.CyclicSylowNormalOddComplement
import CFSG.HardMathSupport.Solomon.Coordinator.L3AFix
public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.LocalAnalysis.GLTheoremA.Pump
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

theorem rtd_nonempty_pSimple_equiv_of_simple {p : ℕ} (hp : p.Prime) {S : Type} [Group S] [Finite S]
    {X : Subgroup S} [IsSimpleGroup ↥X] (hnc : ∃ a b : ↥X, a * b ≠ b * a) {I : Subgroup S}
    (hI : GLAPComponent p X I) : Nonempty (PSimple p I ≃* ↥X) := by
  have hI' : GLAPComponent p (⊤ : Subgroup ↥X) (I.subgroupOf X) := by
    have h := glaPComponent_subgroupOf hp (le_refl X) hI
    rwa [Subgroup.subgroupOf_self] at h
  obtain ⟨f⟩ := rtd_nonempty_pSimple_equiv_top hp hnc hI'
  obtain ⟨g⟩ := nonempty_pQuot_equiv_subgroupOf p hI.1
  exact ⟨(QuotientGroup.congr _ _ g (Subgroup.map_center_eq g)).symm.trans f⟩

theorem rtd_false_of_component_of_solvable {Y : Type} [Group Y] [Finite Y] {p : ℕ}
    {F S J : Subgroup Y} (hS : Group.IsSolvable ↥S) (hFS : ⁅F, F⁆ ≤ S)
    (hJ : GLAPComponent p F J) : False := by
  have hperf : ⁅J, J⁆ = J := glaPComponent_perfect hJ
  have hJS : J ≤ S := by
    calc J = ⁅J, J⁆ := hperf.symm
      _ ≤ ⁅F, F⁆ := Subgroup.commutator_mono hJ.1 hJ.1
      _ ≤ S := hFS
  exact glaPComponent_ne_bot' hJ (rtd_eq_bot_of_perfect_of_solvable hS hJS hperf)

theorem rtd_coprime_three_of_sq {G : Type*} [Group G] [Finite G]
    (hZ : ∀ z ∈ Subgroup.center G, z ^ 2 = 1) :
    Nat.Coprime 3 (Nat.card (Subgroup.center G)) := by
  have hp : IsPGroup 2 ↥(Subgroup.center G) := by
    intro z
    refine ⟨1, ?_⟩
    apply Subtype.ext
    simpa [pow_one] using hZ z z.2
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  rw [hn]
  exact Nat.Coprime.pow_right _ (by norm_num)

theorem rtd_nonempty_pSimple_equiv_quasisimple {Y : Type} [Group Y] [Finite Y] {X J : Subgroup Y}
    (hJ : GLAPComponent 3 X J) {G : Type} [Group G] (eJ : G ≃* J)
    (hG : CFSG.Open.IsQuasisimple G) (hZ : Nat.Coprime 3 (Nat.card (Subgroup.center G))) :
    Nonempty (PSimple 3 J ≃* G ⧸ Subgroup.center G) := by
  have hQ : CFSG.Open.IsQuasisimple (PQuot 3 J) :=
    isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hJ
  have hJq : CFSG.Open.IsQuasisimple ↥J :=
    Open.IsQuasisimple.of_mulEquiv eJ.symm hG
  have hnt : GLAPPrimeCore 3 ↥J ≠ ⊤ := by
    intro htop
    have e := QuotientGroup.quotientMulEquivOfEq htop
    have : Subsingleton (↥J ⧸ (⊤ : Subgroup ↥J)) := QuotientGroup.subsingleton_quotient_top
    have hsub : Subsingleton (PQuot 3 J) := e.toEquiv.subsingleton
    have hntriv : Nontrivial (PQuot 3 J) := by
      have := hQ.2.toNontrivial
      exact (QuotientGroup.mk'_surjective (Subgroup.center (PQuot 3 J))).nontrivial
    exact not_subsingleton _ hsub
  have hZJ : Nat.Coprime 3 (Nat.card (Subgroup.center ↥J)) := by
    rw [← Nat.card_congr (Subgroup.centerCongr eJ).toEquiv]
    exact hZ
  have hP1 : GLAPPrimeCore 3 ↥J = Subgroup.center ↥J :=
    le_antisymm (le_center_of_normal_of_isQuasisimple hJq inferInstance hnt)
      (ComponentInitial.le_pPrimeCore inferInstance hZJ)
  let e1 : PQuot 3 J ≃* ↥J ⧸ Subgroup.center ↥J := QuotientGroup.quotientMulEquivOfEq hP1
  let e2 : (↥J ⧸ Subgroup.center ↥J) ≃* G ⧸ Subgroup.center G :=
    QuotientGroup.congr _ _ eJ.symm (Subgroup.map_center_eq eJ.symm)
  let e12 : PQuot 3 J ≃* G ⧸ Subgroup.center G := e1.trans e2
  have hperf : Group.IsPerfect G := (Group.isPerfect_def).2 hG.1
  have hc : Subgroup.center (PQuot 3 J) = ⊥ := by
    have h1 := Subgroup.map_center_eq e12
    rw [Group.IsPerfect.center_quotient_center_eq_bot G] at h1
    exact (Subgroup.map_eq_bot_iff_of_injective _ e12.injective).1 h1
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).trans e12⟩

theorem rtd_exists_pSimple_equiv_map {S S' : Type} [Group S] [Group S'] [Finite S] {p : ℕ}
    (hp : p.Prime) (e : S ≃* S') (α : MulAut S) {I : Subgroup S}
    (hI : GLAPComponent p (fixSubgroup α) I) :
    GLAPComponent p (fixSubgroup (MulAut.congr e α)) (I.map e.toMonoidHom) ∧
      Nonempty (PSimple p I ≃* PSimple p (I.map e.toMonoidHom)) := by
  have : Finite S' := Finite.of_equiv S e.toEquiv
  have hfix : fixSubgroup (MulAut.congr e α) = (fixSubgroup α).map e.toMonoidHom := by
    ext y'
    rw [Subgroup.mem_map]
    constructor
    · intro h
      refine ⟨e.symm y', ?_, by simp⟩
      rw [mem_fixSubgroup]
      apply e.injective
      have h' := mem_fixSubgroup.1 h
      rw [MulAut.congr_apply] at h'
      simpa using h'
    · rintro ⟨y, hy, rfl⟩
      rw [mem_fixSubgroup, MulAut.congr_apply]
      simp [mem_fixSubgroup.1 hy]
  refine ⟨?_, ?_⟩
  · rw [hfix]
    refine glaPComponent_map hp e.toMonoidHom ?_ hI
    have : (e.toMonoidHom).ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 e.injective
    rw [this, inf_bot_eq, Subgroup.card_bot]
    exact Nat.coprime_one_right p
  · exact ⟨QuotientGroup.congr _ _
      (QuotientGroup.congr _ _ (I.equivMapOfInjective e.toMonoidHom e.injective)
        (glaPPrimeCore_map_iso p (I.equivMapOfInjective e.toMonoidHom e.injective)))
      (Subgroup.map_center_eq _)⟩

theorem rtd_kLevel_le_two {S : Type} [Group S] (h : catalogIs S (k2 3)) : kLevel 3 S ≤ 2 := by
  unfold kLevel
  split_ifs <;> first | omega

theorem rtd_kLevel_le_three {S : Type} [Group S] (h : catalogIs S (k3 3)) : kLevel 3 S ≤ 3 := by
  unfold kLevel
  split_ifs <;> first | omega

end CFSG.LocalAnalysis.GLTheoremA
