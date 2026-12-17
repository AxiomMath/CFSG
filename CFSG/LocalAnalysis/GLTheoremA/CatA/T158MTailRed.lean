module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.T158MRed
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_7
import CFSG.Shared.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T158

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement

@[expose] def T158NormConj (Q : TauCeti.CFSGIndex → Prop) : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ) (K B : Subgroup X) (x₁ x₂ : X) (L₁ L₂ : Subgroup X),
    catalogIs (PSimple p K) Q → T158Hyp p K B x₁ x₂ L₁ L₂ → T158Concl15 p K B x₂ L₁ →
      ∀ (g : X), ∀ b ∈ B, ∀ y : X, g * y * g⁻¹ ∈ K ↔ g * (b * y * b⁻¹) * g⁻¹ ∈ K

@[expose] def T158TailFaith (Q : TauCeti.CFSGIndex → Prop) : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ) (K B : Subgroup X) (x₁ x₂ : X) (L₁ L₂ : Subgroup X),
    catalogIs (PSimple p K) Q → T158Hyp p K B x₁ x₂ L₁ L₂ → T158Concl15 p K B x₂ L₁ →
      ∀ T : Subgroup X, IsPGroup 2 T → B ≤ Subgroup.normalizer (T : Set X) →
        T ≤ centModSubgroup p K → T = ⊥

@[expose] def T158TailModel (Q : TauCeti.CFSGIndex → Prop) : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ) (K B : Subgroup X) (x₁ x₂ : X) (L₁ L₂ : Subgroup X),
    catalogIs (PSimple p K) Q → T158Hyp p K B x₁ x₂ L₁ L₂ → T158Concl15 p K B x₂ L₁ →
      ∀ T : Subgroup X, IsPGroup 2 T → T ≤ Subgroup.normalizer (K : Set X) →
        B ≤ Subgroup.normalizer (T : Set X) → (⁅T, B⁆ : Subgroup X) ≤ centModSubgroup p K

section Comm

variable {X : Type} [Group X]

theorem commutator_le_normalizer_of_conj {K T B : Subgroup X}
    (hB : ∀ (g : X), ∀ b ∈ B, ∀ y : X, g * y * g⁻¹ ∈ K ↔ g * (b * y * b⁻¹) * g⁻¹ ∈ K) :
    (⁅T, B⁆ : Subgroup X) ≤ Subgroup.normalizer (K : Set X) := by
  rw [Subgroup.commutator_le]
  intro t _ b hb
  rw [Subgroup.mem_normalizer_iff]
  intro k
  have h1 : k ∈ K ↔ b⁻¹ * k * b ∈ K := by
    have := hB 1 b hb (b⁻¹ * k * b)
    simp only [one_mul, inv_one, mul_one] at this
    rw [this]
    group
  have h2 : b⁻¹ * k * b ∈ K ↔ t * b * t⁻¹ * (b⁻¹ * k * b) * t * b⁻¹ * t⁻¹ ∈ K := by
    have := hB t b hb (t⁻¹ * (b⁻¹ * k * b) * t)
    have e1 : t * (t⁻¹ * (b⁻¹ * k * b) * t) * t⁻¹ = b⁻¹ * k * b := by group
    have e2 : t * (b * (t⁻¹ * (b⁻¹ * k * b) * t) * b⁻¹) * t⁻¹ =
        t * b * t⁻¹ * (b⁻¹ * k * b) * t * b⁻¹ * t⁻¹ := by group
    rw [e1, e2] at this
    exact this
  rw [h1, h2, commutatorElement_def]
  have e3 : t * b * t⁻¹ * (b⁻¹ * k * b) * t * b⁻¹ * t⁻¹ = t * b * t⁻¹ * b⁻¹ * k * (t * b * t⁻¹ * b⁻¹)⁻¹ := by
    group
  rw [e3]

end Comm

theorem t158TailOn_of {Q : TauCeti.CFSGIndex → Prop} (hN : T158NormConj Q) (hF : T158TailFaith Q)
    (hM : T158TailModel Q) : T158TailOn Q := by
  intro X _ _ p K B x₁ x₂ L₁ L₂ hQ hh hc T _ hT2 hBT
  have hc0 := hc
  obtain ⟨hp3, -⟩ := hc
  have hBel : IsElemAbelian p B := hh.hyp.1.2.2.1
  have hT₁T : (⁅T, B⁆ : Subgroup X) ≤ T := commutator_le_left_of_le_normalizer hBT
  have hT₁2 : IsPGroup 2 (⁅T, B⁆ : Subgroup X) := hT2.to_le hT₁T
  have hBT₁ : B ≤ Subgroup.normalizer ((⁅T, B⁆ : Subgroup X) : Set X) := normalizer_commutator_of_normalizes hBT
  have hT₁K : (⁅T, B⁆ : Subgroup X) ≤ Subgroup.normalizer (K : Set X) :=
    commutator_le_normalizer_of_conj (hN X p K B x₁ x₂ L₁ L₂ hQ hh hc0)
  have hcop : Nat.Coprime (Nat.card B) (Nat.card T) := by
    subst hp3
    obtain ⟨m, hm⟩ := (RankThreeTheoremC.isPGroup_of_openIsElemAbelian hBel).exists_card_eq
    obtain ⟨n, hn⟩ := hT2.exists_card_eq
    rw [hm, hn]
    exact Nat.Coprime.pow m n (by norm_num)
  have hcomm : ⁅⁅T, B⁆, B⁆ = (⁅T, B⁆ : Subgroup X) := GH74.GLS.Stage2.Signalizer.Odd87.CoreA.commutator_commutator_eq_of_coprime hBT hcop
  have hcent : (⁅T, B⁆ : Subgroup X) ≤ centModSubgroup p K := by
    have := hM X p K B x₁ x₂ L₁ L₂ hQ hh hc0 (⁅T, B⁆) hT₁2 hT₁K hBT₁
    rwa [hcomm] at this
  exact hF X p K B x₁ x₂ L₁ L₂ hQ hh hc0 (⁅T, B⁆) hT₁2 hBT₁ hcent

end CFSG.LocalAnalysis.GLTheoremA.T158

end
