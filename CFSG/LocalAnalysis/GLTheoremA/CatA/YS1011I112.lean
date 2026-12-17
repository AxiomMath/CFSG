module

public import CFSG.LocalAnalysis.GLTheoremA.S12.Inputs122
public import CFSG.LocalAnalysis.StandardType.ChevTwoMarking
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.LocalAnalysis.SeitzReduction.CrossChar
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Shared.LocalAnalysis.StandardType.ChevTwoMarking

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

private theorem tri_halfSplit (lab : GLALabel) (c : Prop) (h : lab.tag = .D ∨ lab.tag = .triD4) :
    GLAHalfSplit16 3 lab c := by
  rcases two_pow_mod_three lab.n with h1 | h2
  · have hd : 3 ∣ 2 ^ lab.n - 1 := by omega
    rcases h with ht | ht
    · exact Or.inl (Or.inl ⟨by simp [CFSG.Assembly.LargeEvenUntwisted, ht], hd⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ht), hd⟩)))
  · have hd : 3 ∣ 2 ^ lab.n + 1 := by omega
    rcases h with ht | ht
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl ht), hd⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨by simp [CFSG.Assembly.LargeEvenUntwisted, ht],
        by simp [ht], by simp [ht], hd⟩))

private theorem tri_tag_D (lab : GLALabel) (h : CFSG.StandardType.markTag lab = .POmegaPlus) :
    lab.tag = .D := by
  obtain ⟨t, r, n⟩ := lab
  cases t <;> simp only [CFSG.StandardType.markTag] at h <;> (try split_ifs at h) <;> simp_all

private theorem tri_tag_T (lab : GLALabel) (h : CFSG.StandardType.markTag lab = .trialityD4) :
    lab.tag = .triD4 := by
  obtain ⟨t, r, n⟩ := lab
  cases t <;> simp only [CFSG.StandardType.markTag] at h <;> (try split_ifs at h) <;> simp_all

private theorem tri_labelOf {G : Type} [Group G] {J : Subgroup G} (hq : CFSG.Open.IsQuasisimple ↥J)
    {t : CFSG.Open.StatedLieTag} {n f : ℕ}
    (hM : CFSG.Blueprint.LieModel (↥J ⧸ Subgroup.center ↥J) t n 2 f) (Φ : GLALabel → Prop)
    (hΦ : ∀ lab : GLALabel, CFSG.StandardType.markTag lab = t → Φ lab) :
    ∃ lab : GLALabel, LabelOf J lab ∧ Φ lab := by
  obtain ⟨hc, lab, hlab, hraw⟩ :=
    CFSG.StandardType.Canonical.largeEvenMarking_of_lieModel_centerQuot hq.1 hM
  obtain ⟨R, hR, I, F, hs, hna, θ, hP⟩ := CFSG.StandardType.largeEvenRawDatum_exists hraw
  have hraw' : CFSG.Assembly.LargeEvenRawDatum lab (fun R _ I F => IsSimpleGroup R ∧
      (∃ a b : R, a * b ≠ b * a) ∧ ∃ θ : ↥J ⧸ Subgroup.center ↥J ≃* R, lab = lab) :=
    CFSG.StandardType.Canonical.largeEvenRawDatum_imp hlab (fun R _ I F h => h.2.1)
      (fun R _ I F h _ => ⟨h.1, h.2.1, by obtain ⟨θ, -⟩ := h.2.2; exact ⟨θ, rfl⟩⟩) hraw
  exact ⟨lab, ⟨hc, lab, hlab, hraw'⟩, hΦ lab hP.1⟩

private theorem tri_D4 {i : TauCeti.CFSGIndex} (h : isD4any i) : ∃ (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.D 4 q).Valid), i = .lie ⟨.D 4 q, hv⟩ ∧ q.p = 2 := by
  obtain ⟨j, rfl, hj⟩ := tri_lie_of_onLie h
  obtain ⟨d, hv⟩ := j
  split at hj
  next q heq => subst heq; exact ⟨q, hv, rfl, hj⟩
  next => exact hj.elim

private theorem tri_T {i : TauCeti.CFSGIndex}
    (h : onLie (fun | .trialityD4 _ => True | _ => False) i) : ∃ (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid), i = .lie ⟨.trialityD4 q, hv⟩ := by
  obtain ⟨j, rfl, hj⟩ := tri_lie_of_onLie h
  obtain ⟨d, hv⟩ := j
  split at hj
  next q heq => subst heq; exact ⟨q, hv, rfl⟩
  next => exact hj.elim

theorem trihalf_holds (G : Type) [Group G] [Finite G] : TriHalfSplitAt G := by
  intro X J hJ hq hchev hcase
  obtain ⟨eJ⟩ := tri_quot_equiv hJ hq
  rcases hcase with hD | hT
  · obtain ⟨i, hi, ⟨eS⟩⟩ := hD
    obtain ⟨q, hv, rfl, hq2⟩ := tri_D4 hi
    have hM : CFSG.Blueprint.LieModel (↥J ⧸ Subgroup.center ↥J) .POmegaPlus 4 2 q.exponent := by
      have h := CFSG.Models.lieModel_D 4 q hv (eJ.trans eS)
      rw [hq2] at h
      exact CFSG.StandardType.ChevTwo.blueprintLieModel_of_modelsLieModel
        (by simp [CFSG.Blueprint.classicalTags]) h
    obtain ⟨lab, hlab, hΦ⟩ := tri_labelOf hq hM (fun lab => (lab.tag = .D ∨ lab.tag = .triD4) ∧
        GLAHalfSplit16 3 lab (Subgroup.center ↥J = ⊥))
      (fun lab h => ⟨Or.inl (tri_tag_D lab h), tri_halfSplit lab _ (Or.inl (tri_tag_D lab h))⟩)
    exact ⟨lab, hlab, hΦ⟩
  · obtain ⟨i, hi, ⟨eS⟩⟩ := hT
    obtain ⟨q, hv, rfl⟩ := tri_T hi
    by_cases hp2 : q.p = 2
    · have hB := CFSG.TauCetiBridge.Even.chevalleyBridgesAll
      have hM : CFSG.Blueprint.LieModel (↥J ⧸ Subgroup.center ↥J) .trialityD4 0 2 q.exponent :=
        Or.inr (Or.inl ⟨rfl, by simp [CFSG.Blueprint.chevalleyExceptionalTags],
          ⟨Nat.prime_two, q.exponent_pos, rfl⟩,
          CFSG.StandardType.ChevTwo.twistedChevalleyModel_of_bridge hB.trialityD4 q hv hp2 (eJ.trans eS)⟩)
      obtain ⟨lab, hlab, hΦ⟩ := tri_labelOf hq hM (fun lab => (lab.tag = .D ∨ lab.tag = .triD4) ∧
          GLAHalfSplit16 3 lab (Subgroup.center ↥J = ⊥))
        (fun lab h => ⟨Or.inr (tri_tag_T lab h), tri_halfSplit lab _ (Or.inr (tri_tag_T lab h))⟩)
      exact ⟨lab, hlab, hΦ⟩
    · exact (tri_odd_false hv hp2 eS hchev).elim

end CFSG.LocalAnalysis.GLTheoremA
