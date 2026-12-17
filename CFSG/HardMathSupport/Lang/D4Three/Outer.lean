module

public import CFSG.HardMathSupport.Lang.E27Lie.TrialityAll

public noncomputable section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Lang.D4Three

open CFSG CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)



variable {K : Type} [Field K] [Finite K]

theorem sigma_ne_one {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 3)
    (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f)) : σ ≠ 1 := by
  intro h
  have hc := CFSG.RankThree.PartOne.KGD.card_fixSubfield_cube hp hf hK σ hσ
  have htop : fixSubfield σ = ⊤ := by
    ext c
    simp [h]
  rw [htop] at hc
  have hc' : Nat.card K = p ^ f := by
    rw [← hc]
    exact (Nat.card_congr Subfield.topEquiv.toEquiv).symm
  have hp1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  rw [hK] at hc'
  nlinarith [hp1, pow_pos (lt_trans Nat.zero_lt_one hp1) 2]

theorem fieldActor_not_inner {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = (p ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    fieldActor (t := TwistTag.D4) σ σ ∉ inner (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) := by
  obtain ⟨⟨Θ, hΘ, hker⟩, -⟩ := exists_theta hp hf hK σ hσ
  intro hin
  have h1 : Θ (fieldActor (t := TwistTag.D4) σ σ) = σ :=
    hΘ _ 1 σ (by rw [map_one, one_mul])
  have h2 : fieldActor (t := TwistTag.D4) σ σ ∈ Θ.ker := by rw [hker]; exact hin
  rw [MonoidHom.mem_ker] at h2
  exact sigma_ne_one hp hf hK σ hσ (h1.symm.trans h2)

theorem model_graphFixedRootGroup {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = (p ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    TwistedChevalleyModel (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) .D4 (p ^ f) := by
  obtain ⟨-, ⟨e⟩⟩ := exists_theta hp hf hK σ hσ
  exact ⟨K, inferInstance, inferInstance, hK, σ.toRingHom, hσ, ⟨e.symm⟩⟩

theorem twentySeven_dvd_fixedSubgroup_graphFixed {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = (p ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f))
    (α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)) (hα3 : α ^ 3 = 1)
    (hαin : α ∉ inner (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)) :
    27 ∣ Nat.card (fixedSubgroup α) :=
  CFSG.HardMathSupport.Lang.E27Lie.twentySeven_dvd_fixedSubgroup_trialityD4_model hp hf _
    (model_graphFixedRootGroup hp hf hK σ hσ) α hα3 hαin

end CFSG.HardMathSupport.Lang.D4Three
