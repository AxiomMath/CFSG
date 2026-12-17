module

public import CFSG.GH74.AS16.E2.Outer4
public import CFSG.GH74.AS16.E2.OuterChecks
public import CFSG.GH74.AS16.E2.Local3Models
public import CFSG.GH74.AS16.E2.Tables
public import CFSG.GH74.KGroups.L33Tables
public meta import CFSG.GH74.AS16.E2.OuterChecks
public meta import CFSG.GH74.KGroups.L33Tables
public import Certificates.Certificate5000
public import Certificates.Certificate5001
public import Certificates.Certificate5120
public import Certificates.Certificate5121
public import CFSG.GH74.AS16.E2.Data3
public meta import CFSG.GH74.AS16.E2.Delta3
import Certificates.Kernel.PermCent.KL33Glue
import Certificates.Kernel.PermCent.KL33OuterGlue

public section

namespace CFSG.GH74.AS16.E2

open CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Blueprint CFSG.GH74.KGroups
open CFSG.GH74.E2 hiding Hyp
open CFSG.GH74.Uniqueness (S_CorZD)

theorem l33_model
    {K : Type} [Group K] (hK : ShapeL33 K) :
    ∃ M : AutModel K (Equiv.Perm (Fin 26)), M.P = L33.QP.originalSubgroup ∧
      M.A = L33.QA.originalSubgroup ∧ M.P ≤ M.A ∧ Nonempty (K ≃* L33.QP.originalSubgroup) := by
  obtain ⟨e⟩ := L33.equiv_of_lieModel hK
  obtain ⟨M, hP, hA⟩ := L33.autModel e
  refine ⟨M, hP, hA, ?_, ⟨e⟩⟩
  rw [hP, hA]
  exact Kernel.PkCV.L33R.Glue.QP_le_QA

theorem outerTable_L33
    {K : Type} [Group K] (hK : ShapeL33 K) : OuterTable K := by
  obtain ⟨M, hP, hA, hPA, -⟩ := l33_model hK
  refine outerTable_of_model M hPA ?_ ?_ ?_
  · rw [hA, hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_outCent3
  · rw [hA, hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_bang
  · rw [hA, hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_innerSq

theorem outerCycTable_L33
    {K : Type} [Group K] (hK : ShapeL33 K) : OuterCycTable K := by
  obtain ⟨M, hP, hA, hPA, -⟩ := l33_model hK
  refine outerCycTable_of_model M hPA ?_
  rw [hA, hP]
  exact Kernel.PkCV.L33R.OuterGlue.l33_cyc

theorem outerSylowTable_L33
    {K : Type} [Group K] (hK : ShapeL33 K) (Q : Subgroup K)
    (hQ : IsPGroup 2 Q) (hQi : ¬ 2 ∣ Q.index) : OuterSylowTable K Q := by
  obtain ⟨M, hP, hA, hPA, ⟨e⟩⟩ := l33_model hK
  have : Finite K := L33.finite_K e
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSP : L33.QS.originalSubgroup ≤ M.P := by
    rw [hP]
    exact L33.QS_le
  obtain ⟨e', he'⟩ := exists_iso_of_sylow M.P M.e L33.QS.originalSubgroup hSP L33.card_S
    (L33.card_K e) (by decide) (hQ.toSylow hQi)
  have hs := smallCheck_sound L33.QS L33.QS_ok L33.small_ok
  have hcent : ∀ ψ ∈ M.A, (∀ q ∈ L33.QS.originalSubgroup, q * ψ = ψ * q) →
      ψ ∈ L33.QS.originalSubgroup := by
    rw [hA]
    exact Kernel.PkCV.L33R.OuterGlue.l33_sylCent
  have hword : ∃ a ∈ M.P, ∃ b ∈ M.P, a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ a ≠ 1 ∧ b ≠ 1 ∧
      a * L33.s0 = L33.s0 * a ∧ b * L33.s0 = L33.s0 * b ∧ (a * b) ^ 3 = L33.s0 := by
    rw [hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_word
  have hsq : ∀ ψ ∈ M.A, ψ ∉ M.P →
      (∀ q ∈ L33.QS.originalSubgroup, ψ * q * ψ⁻¹ ∈ L33.QS.originalSubgroup) →
      ∀ v ∈ L33.QS.originalSubgroup, v ^ 2 = 1 → v ≠ 1 →
      (∀ c ∈ M.P, c ^ 3 = 1 → c * v = v * c → ψ * c = c * ψ) → ψ ^ 2 = v →
      ∀ q ∈ L33.QS.originalSubgroup, q * v = v * q := by
    rw [hA, hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_sylSq
  have hconj4 : ∀ a ∈ L33.QS.originalSubgroup, a ^ 4 = 1 → a ^ 2 ≠ 1 →
      (∀ c ∈ M.P, c ^ 3 = 1 → c * a ^ 2 = a ^ 2 * c → c * a = a * c) →
      ∃ k ∈ M.P, k⁻¹ * a * k ∈ L33.QS.originalSubgroup ∧
        ∀ y ∈ L33.QS.originalSubgroup, y * (k⁻¹ * a * k) = (k⁻¹ * a * k) * y := by
    rw [hP]
    exact Kernel.PkCV.L33R.OuterGlue.l33_conj4
  exact outerSylowTable_of_model (AM.twist M e') hPA hSP he'
    ⟨L33.s0, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2, hcent, hword⟩ hsq hconj4

theorem rank3Data_L33 :
    Rank3Data ShapeL33 := by
  intro K _ _ hK
  obtain ⟨e⟩ := L33.equiv_of_lieModel hK
  exact ⟨⟨(local3Data_L33 K hK).elemAb9, (local3Data_L33 K hK).exists3⟩, L33.inner3 e⟩

theorem noPairL33Outer_of
    (hZD : S_CorZD) (hD3 : K0Data3) (hS : SmallData ShapeL33) :
    NoPairL33Outer := by
  intro G _ _ T z L hcfg hterm hsh _
  have hZ : Subgroup.center ↥L = ⊥ := hD3.center_bot ↥L (Or.inr (Or.inr (Or.inr (Or.inl hsh))))
  have hR3 : Rank3Sub L := Rank3Sub.of_table (rank3Data_L33 ↥L hsh).1 (rank3Data_L33 ↥L hsh).2
  have hO : OuterSub L := OuterSub.of_table (outerTable_L33 hsh)
  have hSyl : OuterSylow L ((T : Subgroup G) ⊓ L) := by
    have hsyl := hcfg.isSylowOf_inf
    rw [CFSG.ABGLocalTools.isSylowOf_iff] at hsyl
    exact OuterSylow.of_table inf_le_right
      (outerSylowTable_L33 hsh _ hsyl.2.1.comap_subtype hsyl.2.2)
  exact hcfg.false_of_outer hZD hterm hZ hR3 hO (hcfg.smallTable hS hsh) hSyl
    (Or.inr (OuterCyc.of_table (outerCycTable_L33 hsh)))

end CFSG.GH74.AS16.E2
