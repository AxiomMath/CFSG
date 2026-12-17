module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.MIAut
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10FSeitzB2
public import CFSG.LocalAnalysis.GLTheoremA.CatB.Bridges
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I141F

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.ComponentClassification.OuterAutomorphisms (innAutDerived)

theorem u9_exists_quotEquiv_apply_of_perfect_central {J K : Type} [Group J] [Group K] (φ : J →* K)
    (hφ : Function.Surjective φ) (hperf : Group.IsPerfect J) (hker : φ.ker ≤ Subgroup.center J) :
    ∃ ι : (J ⧸ Subgroup.center J) ≃* (K ⧸ Subgroup.center K),
      ∀ x : J, ι (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := by
  let ψ : J →* K ⧸ Subgroup.center K := (QuotientGroup.mk' (Subgroup.center K)).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ
  have hψker : ψ.ker = Subgroup.center J := by
    apply le_antisymm
    · intro x hx
      have hxK : φ x ∈ Subgroup.center K := by
        have h1 : QuotientGroup.mk' (Subgroup.center K) (φ x) = 1 := hx
        exact (QuotientGroup.eq_one_iff _).mp h1
      apply mem_center_of_commutators_central' hperf
      intro y
      apply hker
      simp only [MonoidHom.mem_ker, map_mul, map_inv]
      have h := Subgroup.mem_center_iff.mp hxK (φ y)
      calc φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹ = φ y * φ x * (φ x)⁻¹ * (φ y)⁻¹ := by rw [← h]
        _ = 1 := by group
    · intro x hx
      have hc : φ x ∈ Subgroup.center K := by
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨y, rfl⟩ := hφ g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
      exact (QuotientGroup.eq_one_iff _).mpr hc
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hψker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ), fun x => rfl⟩

theorem u9_exists_pSimple_equiv_centerQuot {A B : Type} [Group A] [Group B] [Finite A] [Finite B] {p : ℕ}
    (hp : p.Prime) (hA : CFSG.Open.IsQuasisimple (A ⧸ GLAPPrimeCore p A))
    (hB : CFSG.Open.IsQuasisimple B) (hB' : Nontrivial (B ⧸ GLAPPrimeCore p B))
    (π : A →* B) (hπ : Function.Surjective π) :
    ∃ ι : ((A ⧸ GLAPPrimeCore p A) ⧸ Subgroup.center (A ⧸ GLAPPrimeCore p A)) ≃*
        (B ⧸ Subgroup.center B),
      ∀ a : A, ι (QuotientGroup.mk (QuotientGroup.mk a)) = QuotientGroup.mk (π a) := by
  have hne : GLAPPrimeCore p B ≠ ⊤ := by
    intro htop
    have : Subsingleton (B ⧸ GLAPPrimeCore p B) := by
      rw [htop]
      exact QuotientGroup.subsingleton_quotient_top
    exact not_subsingleton (B ⧸ GLAPPrimeCore p B) ‹_›
  have hO : GLAPPrimeCore p B ≤ Subgroup.center B :=
    le_center_of_normal_of_isQuasisimple hB inferInstance hne
  have hker : (pQuotMapOfSurjective hp π hπ).ker ≤ Subgroup.center (A ⧸ GLAPPrimeCore p A) :=
    ker_pQuotMapOfSurjective_le_center hp π hπ hA hB'
  obtain ⟨ι₁, h₁⟩ := u9_exists_quotEquiv_apply_of_perfect_central (pQuotMapOfSurjective hp π hπ)
    (pQuotMapOfSurjective_surjective hp π hπ) ⟨hA.1⟩ hker
  obtain ⟨ι₂, h₂⟩ := u9_exists_quotEquiv_apply_of_perfect_central
    (QuotientGroup.mk' (GLAPPrimeCore p B)) (QuotientGroup.mk'_surjective _) ⟨hB.1⟩
    (by rw [QuotientGroup.ker_mk']; exact hO)
  refine ⟨ι₁.trans ι₂.symm, fun a => ?_⟩
  rw [MulEquiv.trans_apply, h₁, MulEquiv.symm_apply_eq]
  exact (h₂ (π a)).symm

private theorem unitary_label_of_markTag {lab : GLALabel}
    (hP : CFSG.StandardType.markTag lab = .PSU ∧ CFSG.StandardType.markRank lab = 3 ∧
      CFSG.StandardType.markChar lab = 2) : lab.tag = .twA := by
  obtain ⟨t, r, n⟩ := lab
  obtain ⟨h1, h2, h3⟩ := hP
  cases t
  case twA => rfl
  case D =>
    simp only [CFSG.StandardType.markTag, CFSG.StandardType.markRank] at h1 h2
    split_ifs at h1 h2
  case twD =>
    simp only [CFSG.StandardType.markTag, CFSG.StandardType.markRank] at h1 h2
    split_ifs at h1 h2
    omega
  all_goals simp [CFSG.StandardType.markTag, CFSG.StandardType.markRank,
    CFSG.StandardType.markChar] at h1 h2 h3 ⊢

section Final


theorem u9_innDiagOn_of_indAut_mem_innAutDerived
    {Γ : Type} [Group Γ] {J : Subgroup Γ} {a : Γ}
    (haJ : a ∈ Subgroup.normalizer (J : Set Γ)) (hq : CFSG.Open.IsQuasisimple (PQuot 3 J))
    (hJU : catalogIs (PSimple 3 J) S9.isU3eight)
    (h : MI.indAut 3 J a haJ ∈ innAutDerived (PSimple 3 J)) :
    S10.InnDiagOn 3 (Subgroup.zpowers a) J := by
  refine ⟨Subgroup.zpowers_le.2 haJ, ?_⟩
  obtain ⟨q, hv, hq8, ⟨e⟩⟩ := CatB.lieIndex_isU3eight hJU
  have hp2 := t2021Layer_p_eq_two_of_card_eq_eight hq8
  have hLM : CFSG.Blueprint.LieModel (PSimple 3 J) CFSG.Open.StatedLieTag.PSU 3 2 q.exponent := by
    have h1 := CFSG.Models.lieModel_twistedA 2 q hv e
    have hc : TauCeti.ValidLieTypeIndex.characteristic ⟨TauCeti.LieTypeIndex.twistedA 2 q, hv⟩ = 2 :=
      (TauCeti.LieTypeIndex.characteristic_twistedA 2 q).trans hp2
    have hf : TauCeti.ValidLieTypeIndex.fieldExponent ⟨TauCeti.LieTypeIndex.twistedA 2 q, hv⟩ =
        q.exponent := TauCeti.LieTypeIndex.fieldExponent_twistedA 2 q
    rw [hc, hf] at h1
    exact CFSG.Models.LieModel.toBlueprint (by decide) h1
  obtain ⟨hX, lab, hlab, hraw⟩ :=
    CFSG.StandardType.Canonical.largeEvenMarking_of_lieModel_centerQuot hq.1 hLM
  obtain ⟨R₀, _, I₀, F₀, -, -, -, hP⟩ := CFSG.StandardType.Canonical.largeEvenRawDatum_exists hraw
  have htag := unitary_label_of_markTag ⟨hP.1, hP.2.1, hP.2.2.1⟩
  have hnd : ¬ MI.DerivedLab lab := by
    rintro (h | h) <;> rw [htag] at h <;> exact absurd h (by decide)
  have hcomm : MI.CAll lab
      (CFSG.StandardType.LargeEvenSimpleGuard CFSG.StandardType.GGInndiagCommEq) :=
    (MI.canonAll_iff_legacyAll hlab hnd _).2
      (CFSG.StandardType.largeEvenLabelAll_inndiagComm_unitary hlab (Or.inl htag))
  have hbody := MI.canonRawInn' Nat.prime_three (by norm_num) hlab
  refine ⟨hX, lab, hlab, CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_
    ((hbody.and hcomm) _ hraw)⟩
  rintro R _ I F ⟨⟨hs, hna, θ, -⟩, hb, hc⟩
  refine ⟨hs, hna, θ, fun a' ha' => ?_⟩
  obtain ⟨hmul, hinv, hinn, -⟩ := hb hs hna
  have hEq : CFSG.StandardType.ggInndiag R I = CFSG.StandardType.ggInndiagComm R := hc hs hna
  have ha'N : a' ∈ Subgroup.normalizer (J : Set Γ) := Subgroup.zpowers_le.2 haJ ha'
  refine ⟨MulAut.congr θ (MI.indAut 3 J a' ha'N), ?_, (MI.induces_indRel_iff ha'N θ).2 rfl⟩
  apply mem_of_mem_ggInndiag hmul hinv hinn
  rw [hEq, CFSG.StandardType.ggInndiagComm_eq_innAutDerived,
    CFSG.ComponentClassification.OuterAutomorphisms.mem_innAutDerived_congr]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha'
  have e' : MI.indAut 3 J (a ^ k) ha'N = (MI.indAut 3 J a haJ) ^ k := by
    unfold MI.indAut
    rw [← map_zpow]
    congr 1
    exact Subtype.ext (by simp [zpow_neg])
  rw [e']
  exact Subgroup.zpow_mem _ h k

end Final

end CFSG.LocalAnalysis.GLTheoremA.I141F

end

namespace CFSG.LocalAnalysis.GLTheoremA.F151
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.ComponentClassification.PerfectAutomorphisms (centerQuotientHom onCenterQuotient onCenterQuotient_apply_mk)
open scoped commutatorElement

public theorem exists_congr_indAut_eq_centerQuotientHom {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {J : Subgroup G}
    (hqP : CFSG.Open.IsQuasisimple (PQuot p J)) (hqJ : CFSG.Open.IsQuasisimple ↥J)
    {y : G} (hy : y ∈ Subgroup.normalizer (J : Set G)) :
    ∃ (ι : PSimple p J ≃* (↥J ⧸ Subgroup.center ↥J))
      (hstab : MulAut.conj y⁻¹ ∈ CFSG.GroupActions.subgroupStabAut J),
      MulAut.congr ι (CFSG.LocalAnalysis.GLTheoremA.MI.indAut p J y hy) =
        centerQuotientHom ↥J (CFSG.GroupActions.subgroupStabRestrict J
          ⟨MulAut.conj y⁻¹, hstab⟩) := by
  classical
  have hN' : y⁻¹ ∈ Subgroup.normalizer (J : Set G) := Subgroup.inv_mem _ hy
  have hstab : MulAut.conj y⁻¹ ∈ CFSG.GroupActions.subgroupStabAut J := by
    show J.map (MulAut.conj y⁻¹).toMonoidHom = J
    exact (Subgroup.mem_normalizer_iff_map_conj_eq).1 hN'
  obtain ⟨ι, hι⟩ := CFSG.LocalAnalysis.GLTheoremA.I141F.u9_exists_pSimple_equiv_centerQuot
    hp hqP hqJ (ComponentClassification.Quasisimple.nontrivial hqP)
    (MonoidHom.id ↥J) Function.surjective_id
  have hι' : ∀ a : ↥J, ι (chevQuotHom p J a) = QuotientGroup.mk a := fun a => hι a
  refine ⟨ι, hstab, ?_⟩
  ext z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
  rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply]
  have hsymm : ι.symm (QuotientGroup.mk a) = chevQuotHom p J a := by
    rw [← hι' a, MulEquiv.symm_apply_apply]
  rw [hsymm]
  rw [show CFSG.LocalAnalysis.GLTheoremA.MI.indAut p J y hy =
      chevAut p J ⟨y⁻¹, Subgroup.inv_mem _ hy⟩ from rfl]
  rw [chevAut_chevQuotHom]
  rw [hι' (J.normalizerMonoidHom ⟨y⁻¹, Subgroup.inv_mem _ hy⟩ a)]
  rw [show centerQuotientHom ↥J (CFSG.GroupActions.subgroupStabRestrict J
      ⟨MulAut.conj y⁻¹, hstab⟩) =
      onCenterQuotient (CFSG.GroupActions.subgroupStabRestrict J
        ⟨MulAut.conj y⁻¹, hstab⟩) from rfl]
  rw [show (QuotientGroup.mk a : ↥J ⧸ Subgroup.center ↥J) =
      QuotientGroup.mk' (Subgroup.center ↥J) a from rfl, onCenterQuotient_apply_mk]
  congr 1

end CFSG.LocalAnalysis.GLTheoremA.F151
