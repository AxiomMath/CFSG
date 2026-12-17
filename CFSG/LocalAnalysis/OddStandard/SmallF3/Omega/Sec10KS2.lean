module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS1
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS2a
public import CFSG.Walter.W67.W1Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint
open scoped commutatorElement

variable {G : Type} [Group G]

private theorem map_pCore_mem {X : Subgroup G} (e : ↥X ≃* SL23) {x : ↥X}
    (hx : x ∈ CFSG.pCore 2 ↥X) : e x ∈ CFSG.pCore 2 SL23 := by
  rw [← CFSG.pCore_map_iso 2 e]
  exact Subgroup.mem_map_of_mem e.toMonoidHom hx

public theorem card_twoCoreIn (X : Subgroup G) (e : ↥X ≃* SL23) : Nat.card (twoCoreIn X) = 8 := by
  unfold twoCoreIn CFSG.inSubgroup
  rw [Subgroup.card_map_of_injective X.subtype_injective]
  calc Nat.card (CFSG.pCore 2 ↥X)
      = Nat.card ((CFSG.pCore 2 ↥X).map e.toMonoidHom) :=
        (Subgroup.card_map_of_injective e.injective).symm
    _ = Nat.card (CFSG.pCore 2 SL23) := by rw [CFSG.pCore_map_iso 2 e]
    _ = 8 := sl23_card_pCore

private theorem sl23_transfer {X : Subgroup G} (e : ↥X ≃* SL23) {w : G} (hw : w ∈ X)
    (hew : e ⟨w, hw⟩ = -1) :
    ∀ a ∈ twoCoreIn X, ∀ b ∈ twoCoreIn X,
      a * b * a⁻¹ * b⁻¹ ∈ zpowers w ∧ a * a ∈ zpowers w := by
  intro a ha b hb
  have haX : a ∈ X := twoCoreIn_le X ha
  have hbX : b ∈ X := twoCoreIn_le X hb
  have haP : (⟨a, haX⟩ : ↥X) ∈ CFSG.pCore 2 ↥X := (mem_twoCoreIn_iff haX).mp ha
  have hbP : (⟨b, hbX⟩ : ↥X) ∈ CFSG.pCore 2 ↥X := (mem_twoCoreIn_iff hbX).mp hb
  have h4a : (e ⟨a, haX⟩) ^ 4 = 1 := by
    have h := map_pCore_mem e haP
    rwa [sl23_pCore_eq_Q8, mem_sl23Q8] at h
  have h4b : (e ⟨b, hbX⟩) ^ 4 = 1 := by
    have h := map_pCore_mem e hbP
    rwa [sl23_pCore_eq_Q8, mem_sl23Q8] at h
  have hq := sl23_q8_comm_sq (e ⟨a, haX⟩) (e ⟨b, hbX⟩) h4a h4b
  constructor
  · let c : ↥X := ⟨a, haX⟩ * ⟨b, hbX⟩ * ⟨a, haX⟩⁻¹ * ⟨b, hbX⟩⁻¹
    have hcval : (c : G) = a * b * a⁻¹ * b⁻¹ := by simp [c]
    have hec : e c = e ⟨a, haX⟩ * e ⟨b, hbX⟩ * (e ⟨a, haX⟩)⁻¹ * (e ⟨b, hbX⟩)⁻¹ := by
      simp only [c, map_mul, map_inv]
    rw [← hcval]
    rcases hq.1 with h | h
    · have hc1 : c = 1 := by
        apply e.injective
        rw [hec, h, map_one]
      rw [hc1]
      exact Subgroup.one_mem _
    · have hcw : c = ⟨w, hw⟩ := by
        apply e.injective
        rw [hec, h, hew]
      rw [hcw]
      exact Subgroup.mem_zpowers w
  · let d : ↥X := ⟨a, haX⟩ * ⟨a, haX⟩
    have hdval : (d : G) = a * a := by simp [d]
    have hed : e d = e ⟨a, haX⟩ * e ⟨a, haX⟩ := by simp only [d, map_mul]
    rw [← hdval]
    rcases hq.2 with h | h
    · have hd1 : d = 1 := by
        apply e.injective
        rw [hed, h, map_one]
      rw [hd1]
      exact Subgroup.one_mem _
    · have hdw : d = ⟨w, hw⟩ := by
        apply e.injective
        rw [hed, h, hew]
      rw [hdw]
      exact Subgroup.mem_zpowers w

theorem sec10KS_Qi_elem [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5) {t : G}
    {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) :
    ∀ a ∈ twoCoreIn K1, ∀ b ∈ twoCoreIn K1,
      a * b * a⁻¹ * b⁻¹ ∈ zpowers z ∧ a * a ∈ zpowers z := by
  obtain ⟨e⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).1
  have hw2 : orderOf z = 2 := hctx.toSec10Z.pocket.1
  have hzK1 : z ∈ K1 := hctx.pocket1.1
  exact sl23_transfer e hzK1 (map_w_eq_neg_one e hzK1 hw2)

theorem sec10KS_twoCore_sup [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5)
    {t : G} {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) :
    secQ K1 K2 = twoCoreIn K1 ⊔ twoCoreIn K2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e1⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).1
  obtain ⟨e2⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).2
  set Q1 : Subgroup G := twoCoreIn K1 with hQ1
  set Q2 : Subgroup G := twoCoreIn K2 with hQ2
  set P : Subgroup G := Q1 ⊔ Q2 with hP
  set K : Subgroup G := K1 ⊔ K2 with hK
  have hw2 : orderOf z = 2 := hctx.toSec10Z.pocket.1
  have hzK1 : z ∈ K1 := hctx.pocket1.1
  have hzK2 : z ∈ K2 := hctx.pocket2.1
  have hcomm : ∀ a ∈ Q1, ∀ b ∈ Q2, a * b = b * a := by
    intro a ha b hb
    exact sec10Z_comm hP5 hpsp hctx a (twoCoreIn_le K1 (hQ1 ▸ ha)) b (twoCoreIn_le K2 (hQ2 ▸ hb))
  have hcardQ1 : Nat.card Q1 = 8 := hQ1 ▸ card_twoCoreIn K1 e1
  have hcardQ2 : Nat.card Q2 = 8 := hQ2 ▸ card_twoCoreIn K2 e2
  have hzQ1 : z ∈ Q1 := by
    rw [hQ1, mem_twoCoreIn_iff hzK1]
    have hmem : e1 ⟨z, hzK1⟩ ∈ CFSG.pCore 2 SL23 := by
      rw [map_w_eq_neg_one e1 hzK1 hw2]
      exact sl23_neg_one_mem_pCore
    have hmap := CFSG.pCore_map_iso 2 e1
    rw [← hmap] at hmem
    obtain ⟨y, hy, hye⟩ := Subgroup.mem_map.mp hmem
    have hy' : y = ⟨z, hzK1⟩ := e1.injective hye
    rwa [hy'] at hy
  have hzQ2 : z ∈ Q2 := by
    rw [hQ2, mem_twoCoreIn_iff hzK2]
    have hmem : e2 ⟨z, hzK2⟩ ∈ CFSG.pCore 2 SL23 := by
      rw [map_w_eq_neg_one e2 hzK2 hw2]
      exact sl23_neg_one_mem_pCore
    have hmap := CFSG.pCore_map_iso 2 e2
    rw [← hmap] at hmem
    obtain ⟨y, hy, hye⟩ := Subgroup.mem_map.mp hmem
    have hy' : y = ⟨z, hzK2⟩ := e2.injective hye
    rwa [hy'] at hy
  have hinf : Q1 ⊓ Q2 = zpowers z := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨hzQ1, hzQ2⟩)
    calc Q1 ⊓ Q2 ≤ K1 ⊓ K2 := inf_le_inf (hQ1 ▸ twoCoreIn_le K1) (hQ2 ▸ twoCoreIn_le K2)
      _ = zpowers z := (sec10KS_main hP5 hC5 hpsp hctx).2.2
  have hcardP : Nat.card P = 32 := by
    have h := (CFSG.Walter.W67.card_sup_mul_card_inf_of_commute Q1 Q2 hcomm).1
    rw [hinf, Nat.card_zpowers, hw2, hcardQ1, hcardQ2] at h
    rw [hP]
    omega
  have hP2 : IsPGroup 2 P := by
    apply IsPGroup.of_card (n := 5)
    rw [hcardP]
    norm_num
  have hPK : P ≤ K := by
    rw [hP, hK]
    exact sup_le ((hQ1 ▸ twoCoreIn_le K1).trans le_sup_left)
      ((hQ2 ▸ twoCoreIn_le K2).trans le_sup_right)
  have hK1Q1 : K1 ≤ normalizer (Q1 : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hQ1 ▸ twoCoreIn_le K1)).mp
      (hQ1 ▸ twoCoreIn_normal_in K1)
  have hK1cen : K1 ≤ centralizer (Q2 : Set G) := by
    intro k hk
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    exact (sec10Z_comm hP5 hpsp hctx k hk q (twoCoreIn_le K2 (hQ2 ▸ hq))).symm
  have hK1Q2 : K1 ≤ normalizer (Q2 : Set G) :=
    hK1cen.trans (Subgroup.centralizer_le_normalizer (Q2 : Set G))
  have hK2Q2 : K2 ≤ normalizer (Q2 : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hQ2 ▸ twoCoreIn_le K2)).mp
      (hQ2 ▸ twoCoreIn_normal_in K2)
  have hK2cen : K2 ≤ centralizer (Q1 : Set G) := by
    intro k hk
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    exact sec10Z_comm hP5 hpsp hctx q (twoCoreIn_le K1 (hQ1 ▸ hq)) k hk
  have hK2Q1 : K2 ≤ normalizer (Q1 : Set G) :=
    hK2cen.trans (Subgroup.centralizer_le_normalizer (Q1 : Set G))
  have hK1P : K1 ≤ normalizer (P : Set G) := by
    rw [hP]
    exact (le_inf hK1Q1 hK1Q2).trans (Subgroup.inf_normalizer_le_normalizer_sup Q1 Q2)
  have hK2P : K2 ≤ normalizer (P : Set G) := by
    rw [hP]
    exact (le_inf hK2Q1 hK2Q2).trans (Subgroup.inf_normalizer_le_normalizer_sup Q1 Q2)
  have hPnorm : (P.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hPK).mpr (by rw [hK]; exact sup_le hK1P hK2P)
  have hPle : P ≤ secQ K1 K2 := by
    have hP2' : IsPGroup 2 (P.subgroupOf K) := hP2.comap_subtype
    have hle : P.subgroupOf K ≤ CFSG.pCore 2 ↥K := le_sSup ⟨hPnorm, hP2'⟩
    calc P = (P.subgroupOf K).map K.subtype := (Subgroup.map_subgroupOf_eq_of_le hPK).symm
      _ ≤ (CFSG.pCore 2 ↥K).map K.subtype := Subgroup.map_mono hle
      _ = secQ K1 K2 := by rw [secQ, twoCoreIn, CFSG.inSubgroup, hK]
  have hRle : secQ K1 K2 ≤ P := by
    have hR2 : IsPGroup 2 (twoCoreIn K) := by
      rw [hK]
      unfold twoCoreIn CFSG.inSubgroup
      exact (CFSG.pCore_isPGroup (G := ↥(K1 ⊔ K2)) (p := 2)).map (K1 ⊔ K2).subtype
    have hR2' : IsPGroup 2 ((twoCoreIn K).subgroupOf K) := hR2.comap_subtype
    have : ((twoCoreIn K).subgroupOf K).Normal := twoCoreIn_normal_in K
    have hP2' : IsPGroup 2 (P.subgroupOf K) := hP2.comap_subtype
    have hKcard : Nat.card ↥K = 288 := sec10KS_card_sup hP5 hC5 hpsp hctx
    have hindex : (P.subgroupOf K).index = 9 := by
      have h := (P.subgroupOf K).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK).toEquiv, hcardP, hKcard] at h
      omega
    have hnotdvd : ¬ 2 ∣ (P.subgroupOf K).index := by
      rw [hindex]
      norm_num
    let S : Sylow 2 ↥K := hP2'.toSylow hnotdvd
    have hScoe : (S : Subgroup ↥K) = P.subgroupOf K := IsPGroup.toSylow_coe hP2' hnotdvd
    have hleR : (twoCoreIn K).subgroupOf K ≤ (S : Subgroup ↥K) := hR2'.le_sylow_of_normal S
    intro x hx
    have hxR : (⟨x, twoCoreIn_le K hx⟩ : ↥K) ∈ (twoCoreIn K).subgroupOf K := hx
    have hxS : (⟨x, twoCoreIn_le K hx⟩ : ↥K) ∈ (S : Subgroup ↥K) := hleR hxR
    rw [hScoe] at hxS
    exact hxS
  exact le_antisymm hRle hPle

theorem sec10KS_Q_elem [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5) {t : G}
    {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) :
    z ∈ secQ K1 K2 ∧ ∀ a ∈ secQ K1 K2, ∀ b ∈ secQ K1 K2,
      a * b * a⁻¹ * b⁻¹ ∈ zpowers z ∧ a * a ∈ zpowers z := by
  have hQ1 := sec10KS_Qi_elem hP5 hC5 hpsp hctx
  have hQ2 := sec10KS_Qi_elem hP5 hC5 hpsp hctx.swap
  have hcomm : ∀ a ∈ twoCoreIn K1, ∀ b ∈ twoCoreIn K2, a * b = b * a := by
    intro a ha b hb
    exact sec10Z_comm hP5 hpsp hctx a (twoCoreIn_le K1 ha) b (twoCoreIn_le K2 hb)
  have hw2 : orderOf z = 2 := hctx.toSec10Z.pocket.1
  have hzK1 : z ∈ K1 := hctx.pocket1.1
  have hzQ1 : z ∈ twoCoreIn K1 := by
    obtain ⟨e1⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).1
    rw [mem_twoCoreIn_iff hzK1]
    have hmem : e1 ⟨z, hzK1⟩ ∈ CFSG.pCore 2 SL23 := by
      rw [map_w_eq_neg_one e1 hzK1 hw2]
      exact sl23_neg_one_mem_pCore
    have hmap := CFSG.pCore_map_iso 2 e1
    rw [← hmap] at hmem
    obtain ⟨y, hy, hye⟩ := Subgroup.mem_map.mp hmem
    have hy' : y = ⟨z, hzK1⟩ := e1.injective hye
    rwa [hy'] at hy
  rw [sec10KS_twoCore_sup hP5 hC5 hpsp hctx]
  refine ⟨Subgroup.mem_sup_left hzQ1, ?_⟩
  intro a ha b hb
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := LocalAnalysis.RankThreeTheoremC.u3l42_decomp hcomm ha
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := LocalAnalysis.RankThreeTheoremC.u3l42_decomp hcomm hb
  constructor
  · rw [← commutatorElement_def,
      comm_prod hcomm ha1 hb1 ha2 hb2,
      commutatorElement_def, commutatorElement_def]
    exact Subgroup.mul_mem _ (hQ1 a1 ha1 b1 hb1).1 (hQ2 a2 ha2 b2 hb2).1
  · rw [square_prod_of_commute hcomm ha1 ha2]
    exact Subgroup.mul_mem _ (hQ1 a1 ha1 a1 ha1).2 (hQ2 a2 ha2 a2 ha2).2

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem mem_twoCoreIn_of_orderOf_eq_two {X : Subgroup G} (e : ↥X ≃* SL23) {z : G}
    (hz : z ∈ X) (hz2 : orderOf z = 2) : z ∈ twoCoreIn X := by
  rw [mem_twoCoreIn_iff hz]
  have hmem : e ⟨z, hz⟩ ∈ CFSG.pCore 2 SL23 := by
    rw [map_w_eq_neg_one e hz hz2]
    exact sl23_neg_one_mem_pCore
  rw [← CFSG.pCore_map_iso 2 e] at hmem
  obtain ⟨y, hy, hye⟩ := Subgroup.mem_map.mp hmem
  have hy' : y = ⟨z, hz⟩ := e.injective hye
  rwa [hy'] at hy

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem mem_zpowers_of_mul_self_eq_one {X : Subgroup G} (e : ↥X ≃* SL23) {z w : G}
    (hz : z ∈ X) (hz2 : orderOf z = 2) (hw : w ∈ X) (hw2 : w * w = 1) :
    w ∈ zpowers z := by
  have hw' : (⟨w, hw⟩ : ↥X) * ⟨w, hw⟩ = 1 := Subtype.ext (by simpa using hw2)
  have hwe : e ⟨w, hw⟩ * e ⟨w, hw⟩ = 1 := by rw [← map_mul, hw', map_one]
  rcases sl23_unique_involution (e ⟨w, hw⟩) hwe with h | h
  · have hw1 : (⟨w, hw⟩ : ↥X) = 1 := by apply e.injective; rw [h, map_one]
    rw [show w = 1 from congrArg Subtype.val hw1]
    exact Subgroup.one_mem _
  · have hwz : (⟨w, hw⟩ : ↥X) = ⟨z, hz⟩ := by
      apply e.injective
      rw [h, map_w_eq_neg_one e hz hz2]
    rw [show w = z from congrArg Subtype.val hwz]
    exact Subgroup.mem_zpowers z

end CFSG.OddStandard.SmallF3.Omega
