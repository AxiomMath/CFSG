module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10JW
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS2
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec10J_cent_eq [Finite G] (h102 : Asc82Lemma102) (hP5 : Asc82FactPockets5)
    (hC5 : Asc82FactCentZ5) (hb : Asc82Basic10) {t : G} {L S : Subgroup G} {z : G}
    {K1 K2 : Subgroup G} (hctx : Sec10Ctx G t L S z K1 K2) {V : Subgroup G} (hVS : V ≤ S)
    (_hzV : z ∈ V) (hV : IsElemAbelianMod z V) :
    centralizer (L : Set G) ⊓ (V ⊔ secW t K1 K2) = zpowers t := by
  obtain ⟨hpsp, htC, htnotL, htS, hN, hsyl⟩ := hb G t L S z hctx.toSec10Z
  have hWleS : secW t K1 K2 ≤ S := sec10J_W_le hP5 hb hctx
  have hUS : V ⊔ secW t K1 K2 ≤ S := sup_le hVS hWleS
  have hU2 : IsPGroup 2 (V ⊔ secW t K1 K2 : Subgroup G) := hctx.sylow.2.1.to_le hUS
  have htW : t ∈ secW t K1 K2 := by
    rw [secW]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers t)
  have htU : t ∈ V ⊔ secW t K1 K2 := Subgroup.mem_sup_right htW
  have htC' : t ∈ centralizer (L : Set G) ⊓ (V ⊔ secW t K1 K2) := ⟨htC, htU⟩
  refine le_antisymm ?_ (zpowers_le.2 htC')
  by_contra hle
  have hCne : centralizer (L : Set G) ⊓ (V ⊔ secW t K1 K2) ≠ zpowers t :=
    fun h => hle (le_of_eq h)
  have hC2 : IsPGroup 2 (centralizer (L : Set G) ⊓ (V ⊔ secW t K1 K2) : Subgroup G) :=
    hU2.to_le inf_le_right
  have hccyc : IsCyclic (centralizer (L : Set G) ⊓ (V ⊔ secW t K1 K2) : Subgroup G) :=
    isCyclic_of_isPGroup_le_centralizer h102 hctx.toSec10Z.toSec10Setting inf_le_left hC2
  obtain ⟨u, huC, hu2⟩ :=
    exists_sq_eq_of_isCyclic_two hccyc hC2 htC' hctx.involution hCne
  have huU : u ∈ V ⊔ secW t K1 K2 := huC.2
  obtain ⟨v, hvV, w, hwW, huvw⟩ :=
    exists_mul_of_mem_sup_of_normalizes
      (fun v hv w hw => sec10J_W_normal hP5 hb hctx v (hVS hv) w hw) huU
  obtain ⟨q, hqQ, hwq⟩ := sec10J_mem_W hP5 hb hctx w hwW
  have hvS : v ∈ S := hVS hvV
  have hvt : v * t = t * v := mem_centralizer_singleton_iff.mp (hctx.sylow.1 hvS)
  have hqS : q ∈ S := (sec10J_Q_le hP5 hb hctx hqQ).1
  have hqt : q * t = t * q := mem_centralizer_singleton_iff.mp (hctx.sylow.1 hqS)
  have htt : t * t = 1 := by rw [← sq, ← hctx.involution, pow_orderOf_eq_one]
  have h1 : t = (v * w) * (v * w) := by rw [← hu2, huvw]
  have hmain : (v * w) * (v * w) = (v * v) * ((v⁻¹ * q * v) * q) := by
    rcases hwq with hwq | hwq
    · rw [hwq]; group
    · rw [hwq]
      have hkey : (v⁻¹ * (q * t) * v) * (q * t) = (v⁻¹ * q * v) * q := by
        calc (v⁻¹ * (q * t) * v) * (q * t)
            = v⁻¹ * q * (t * v) * q * t := by group
          _ = v⁻¹ * q * (v * t) * q * t := by rw [← hvt]
          _ = v⁻¹ * q * v * (t * q) * t := by group
          _ = v⁻¹ * q * v * (q * t) * t := by rw [← hqt]
          _ = v⁻¹ * q * v * q * (t * t) := by group
          _ = v⁻¹ * q * v * q := by rw [htt, mul_one]
      calc (v * (q * t)) * (v * (q * t))
          = (v * v) * ((v⁻¹ * (q * t) * v) * (q * t)) := by group
        _ = (v * v) * ((v⁻¹ * q * v) * q) := by rw [hkey]
  have htform : t = (v * v) * ((v⁻¹ * q * v) * q) := h1.trans hmain
  have hzQ : z ∈ secQ K1 K2 := (sec10KS_Q_elem hP5 hC5 hpsp hctx).1
  have hzQle : zpowers z ≤ secQ K1 K2 := zpowers_le.2 hzQ
  have hvvQ : v * v ∈ secQ K1 K2 := hzQle (hV v hvV v hvV).2
  have hcQ : v⁻¹ * q * v ∈ secQ K1 K2 := by
    have := sec10J_Q_normal hP5 hb hctx v⁻¹ (S.inv_mem hvS) q hqQ
    simpa using this
  have htQ : t ∈ secQ K1 K2 := by
    rw [htform]
    exact (secQ K1 K2).mul_mem hvvQ ((secQ K1 K2).mul_mem hcQ hqQ)
  exact (sec10J_t_notin_Q hP5 hb hctx) htQ

end CFSG.OddStandard.SmallF3.Omega
