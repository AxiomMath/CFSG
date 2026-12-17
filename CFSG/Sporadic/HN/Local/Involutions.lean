module

public import Certificates.Certificate3166
import CFSG.Mathlib.Algebra.Group.Conj
import Certificates.Kernel.HNLocal.Facts
import Certificates.Kernel.HNLocal.Fix
public import CFSG.Sporadic.HN.LocalK

public section

namespace CFSG.Sporadic.HN.Local

open CFSG.Sporadic.F5 CFSG.Sporadic.HN.LocalK

theorem trace_conj {g x : J dHN} : (mat dHN (g * x * g⁻¹)).trace = (mat dHN x).trace := by
  have e : mat dHN (g * x * g⁻¹) = mat dHN g * mat dHN x * mat dHN g⁻¹ := rfl
  have hinv : mat dHN g⁻¹ * mat dHN g = 1 := by
    change ((g⁻¹ * g : J dHN) : GL (Fin dHN.d) (ZMod 5)).val = 1
    rw [inv_mul_cancel]
    rfl
  rw [e, Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]

theorem not_isConj_t2_t4 : ¬ IsConj (wG 12) (wG 13) := fun h => by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  apply CertificateChecks.KernelHNLocal.facts6098.2.2.2.2.1
  rw [← hg, trace_conj]

theorem conj_wG {i : Fin 2} {h : J dHN} :
    (h * wG (12 + i.val) * h⁻¹) ^ 2 = 1 ∧ IsConj (wG (12 + i.val)) (h * wG (12 + i.val) * h⁻¹) := by
  refine ⟨?_, isConj_iff.2 ⟨h, rfl⟩⟩
  rw [conj_pow]
  have : wG (12 + i.val) ^ 2 = 1 := by
    have hi := i.isLt
    obtain h0 | h1 : i.val = 0 ∨ i.val = 1 := by omega
    · rw [h0, Nat.add_zero]
      exact CertificateChecks.KernelHNLocal.t2_sq
    · rw [h1, show (12 : ℕ) + 1 = 13 from rfl]
      exact CertificateChecks.KernelHNLocal.t4_sq
  rw [this, mul_one, mul_inv_cancel]

noncomputable def Pgrp : Subgroup (J dHN) :=
  CertificateChecks.KernelHNLocal.facts6098.2.2.2.2.2.choose

theorem card_Pgrp : Nat.card Pgrp = 2 ^ 14 :=
  CertificateChecks.KernelHNLocal.facts6098.2.2.2.2.2.choose_spec.1

theorem Pgrp_census : ∀ g ∈ Pgrp, g ^ 2 = 1 → g ≠ 1 →
    ∃ (i : Fin 2) (h : J dHN) (m : ℕ), m % 2 = 1 ∧ (g * (h * wG (12 + i.val) * h⁻¹)) ^ m = 1 :=
  CertificateChecks.KernelHNLocal.facts6098.2.2.2.2.2.choose_spec.2

theorem Pgrp_index :
    Pgrp.index = 16664484375 := by
  have h := Pgrp.card_mul_index
  rw [card_Pgrp, Certificates.certificate3166.2.2.2.2.1] at h
  omega

open scoped Pointwise in
theorem exists_conj_mem_Pgrp
    {e : J dHN} (he : orderOf e = 2) : ∃ g : J dHN, g * e * g⁻¹ ∈ Pgrp := by
  have hT : IsPGroup 2 Pgrp := IsPGroup.of_card (n := 14) card_Pgrp
  have hidx : ¬ 2 ∣ Pgrp.index := by rw [Pgrp_index]; decide
  have hE : IsPGroup 2 (Subgroup.zpowers e) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, he, pow_one])
  obtain ⟨Q, hQ⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (J dHN) Q (hT.toSylow hidx)
  refine ⟨g, ?_⟩
  have h1 : MulAut.conj g • e ∈ MulAut.conj g • (Q : Subgroup (J dHN)) :=
    Subgroup.smul_mem_pointwise_smul e _ _ (hQ (Subgroup.mem_zpowers e))
  rw [← Sylow.coe_subgroup_smul, hg, IsPGroup.toSylow_coe, MulAut.smul_def,
    MulAut.conj_apply] at h1
  exact h1

theorem cover_P {g : J dHN} (hg : g ∈ Pgrp) (hg2 : g ^ 2 = 1)
    (hg1 : g ≠ 1) : IsConj (wG 12) g ∨ IsConj (wG 13) g := by
  obtain ⟨i, h, m, hm, hpow⟩ := Pgrp_census g hg hg2 hg1
  obtain ⟨hsq, hc⟩ := conj_wG (i := i) (h := h)
  have hgc := (isConj_of_pow_odd hg2 hsq hm hpow).symm
  have := hc.trans hgc.symm
  rcases i with ⟨_ | _ | _, hi⟩
  · exact Or.inl this
  · exact Or.inr this
  · omega

theorem involution_cover
    (g : J dHN) (hg2 : g ^ 2 = 1) (hg1 : g ≠ 1) :
    IsConj (wG 12) g ∨ IsConj (wG 13) g := by
  obtain ⟨h, hh⟩ := exists_conj_mem_Pgrp (orderOf_eq_prime hg2 hg1)
  have hc : IsConj (h * g * h⁻¹) g := (isConj_iff.2 ⟨h, rfl⟩).symm
  have hs2 : (h * g * h⁻¹) ^ 2 = 1 := by rw [conj_pow, hg2, mul_one, mul_inv_cancel]
  have hs1 : h * g * h⁻¹ ≠ 1 := fun e => hg1 (conj_eq_one_iff.1 e)
  rcases cover_P hh hs2 hs1 with h3 | h3
  · exact Or.inl (h3.trans hc)
  · exact Or.inr (h3.trans hc)

end CFSG.Sporadic.HN.Local
