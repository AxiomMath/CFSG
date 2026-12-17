module

public import CFSG.HardMathSupport.Solomon.Coordinator.I23_26MCAbs
public import CFSG.LocalAnalysis.GL83PartI.I_27_9_3.Component
public import CFSG.Quasithin.Background.A3ComponentsQuotient
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Open.GLADefs

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open
open scoped commutatorElement

section Basic

end Basic

section Component

variable {Y : Type*} [Group Y] [Finite Y]

theorem mc_glaPComponent_three {S D : Subgroup Y} (hDS : D ≤ S) (hn : (D.subgroupOf S).Normal)
    (hq : CFSG.Open.IsQuasisimple ↥D) (h3 : 3 ∣ Nat.card D) : GLAPComponent 3 S D := by
  classical
  let O : Subgroup ↥S := GLAPPrimeCore 3 ↥S
  let π : ↥S →* ↥S ⧸ O := QuotientGroup.mk' O
  let φ : ↥D →* ↥S ⧸ O := π.comp (Subgroup.inclusion hDS)
  have hcop : Nat.Coprime 3 (Nat.card O) :=
    LocalAnalysis.ComponentInitial.ProjectivePlane.coprime_card_GLAPPrimeCore Nat.prime_three ↥S
  have hφ : ∀ d : ↥D, φ d = 1 ↔ (⟨d, hDS d.2⟩ : ↥S) ∈ O := fun d => by
    show QuotientGroup.mk' O (Subgroup.inclusion hDS d) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rfl
  have hker : φ.ker ≤ Subgroup.center ↥D := by
    rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq φ.ker with h | h
    · exact h
    · exfalso
      have hDO : D.subgroupOf S ≤ O := by
        intro x hx
        have hx' : (⟨x, hx⟩ : ↥D) ∈ φ.ker := by rw [h]; trivial
        exact (hφ ⟨x, hx⟩).1 (MonoidHom.mem_ker.1 hx')
      have e0 : ↥(D.subgroupOf S) ≃* ↥D := Subgroup.subgroupOfEquivOfLe hDS
      have hdvd : 3 ∣ Nat.card O :=
        h3.trans ((Nat.card_congr e0.toEquiv).symm ▸ Subgroup.card_dvd_of_le hDO)
      exact Nat.prime_three.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hdvd)
  have hrange : (D.subgroupOf S).map π = φ.range := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨⟨d, hDS d.2⟩, d.2, rfl⟩
  have hqφ : CFSG.Open.IsQuasisimple ↥φ.range := by
    have h1 : CFSG.IsQuasisimple ↥D := CFSG.Quasithin.A3.isQuasisimple_iff_open.mpr hq
    have h2 : CFSG.IsQuasisimple ↥φ.range :=
      CFSG.LocalCores.isQuasisimple_of_surjective h1 φ.rangeRestrict φ.rangeRestrict_surjective
        (by rw [MonoidHom.ker_rangeRestrict]; exact hker)
    exact CFSG.Quasithin.A3.isQuasisimple_iff_open.mp h2
  refine ⟨hDS, IsSubnormal.step hDS hn (IsSubnormal.refl S), ⟨le_top, ?_, ?_⟩, ?_⟩
  · refine IsSubnormal.step le_top ?_ (IsSubnormal.refl _)
    have : ((D.subgroupOf S).map π).Normal :=
      Subgroup.Normal.map hn π (QuotientGroup.mk'_surjective O)
    infer_instance
  · rw [hrange]
    exact hqφ
  · intro J hJD _ heq
    have hperf := AGLEmbedding.commutator_eq_self_of_open_isQuasisimple hq
    have hJdec : ∀ d ∈ D, ∃ j ∈ J, ∃ z ∈ D, (∀ x ∈ D, x * z = z * x) ∧ d = j * z := by
      intro d hd
      have h1 : π ⟨d, hDS hd⟩ ∈ (J.subgroupOf S).map π := by
        change π ⟨d, hDS hd⟩ ∈ (J.subgroupOf S).map (QuotientGroup.mk' (GLAPPrimeCore 3 ↥S)) at *
        rw [heq]
        exact ⟨⟨d, hDS hd⟩, hd, rfl⟩
      obtain ⟨j', hj', hjπ⟩ := h1
      have hz : j'⁻¹ * ⟨d, hDS hd⟩ ∈ O := by
        have := (QuotientGroup.eq (s := O)).1 hjπ
        exact this
      have hjD : (j' : Y) ∈ D := hJD.le hj'
      have hzD : (j' : Y)⁻¹ * d ∈ D := D.mul_mem (D.inv_mem hjD) hd
      have hker' : (⟨(j' : Y)⁻¹ * d, hzD⟩ : ↥D) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, hφ]
        exact hz
      have hcen := Subgroup.mem_center_iff.1 (hker hker')
      refine ⟨j', hj', (j' : Y)⁻¹ * d, hzD, fun x hx => ?_, by group⟩
      exact congrArg Subtype.val (hcen ⟨x, hx⟩)
    have hDJ : D ≤ J := by
      calc D = ⁅D, D⁆ := hperf.symm
        _ ≤ J := by
          rw [Subgroup.commutator_le]
          intro d₁ hd₁ d₂ hd₂
          obtain ⟨j₁, hj₁, z₁, hz₁, hc₁, rfl⟩ := hJdec d₁ hd₁
          obtain ⟨j₂, hj₂, z₂, hz₂, hc₂, rfl⟩ := hJdec d₂ hd₂
          have hj₁D : j₁ ∈ D := hJD.le hj₁
          have hj₂D : j₂ ∈ D := hJD.le hj₂
          rw [mc_comm_mul_mul (a := j₁) (b := j₂) (z₁ := z₁) (z₂ := z₂)
            (hc₁ j₂ hj₂D).symm (hc₁ z₂ hz₂).symm (hc₂ j₁ hj₁D).symm, commutatorElement_def]
          exact J.mul_mem (J.mul_mem (J.mul_mem hj₁ hj₂) (J.inv_mem hj₁)) (J.inv_mem hj₂)
    exact absurd hDJ (not_le_of_gt hJD)

end Component

end CFSG.HardMathSupport.Solomon.Coordinator
