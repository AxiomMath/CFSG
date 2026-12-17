module

public import CFSG.LocalAnalysis.OddStandard.AltStdSmall4G2Setup
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.OddStandard.AltStdSmall4.G2

open Subgroup Matrix
open scoped Pointwise

section Sylow

variable {G : Type} [Group G]

theorem exists_conj_eq_of_le [Finite G] {T O K : Subgroup G}
    (hTN : T ≤ normalizer (O : Set G)) (hT : IsPGroup 2 T) (hO : Nat.Coprime 2 (Nat.card O))
    (hK : K ≤ T ⊔ O) (hKp : IsPGroup 2 K) (hKc : Nat.card K = Nat.card T) :
    ∃ o ∈ O, K = conjSub o T := by
  obtain ⟨a, ha⟩ := hT.exists_card_eq
  have hOT : O ⊓ T = ⊥ :=
    (Disjoint.eq_bot (_root_.Subgroup.disjoint_of_coprime_natCard (by rw [ha]; exact (Nat.Coprime.pow_left a hO).symm)))
  have hcard : Nat.card ↥(T ⊔ O) = Nat.card T * Nat.card O := by
    rw [sup_comm, ComponentClassification.AschbacherTheorem5.DeltaGlobal.card_sup_of_inf_eq_bot hTN hOT, mul_comm]
  have hK' : IsPGroup 2 (K.subgroupOf (T ⊔ O)) := hKp.of_equiv (subgroupOfEquivOfLe hK).symm
  have hidx : ¬ 2 ∣ (K.subgroupOf (T ⊔ O)).index := by
    have h1 := Subgroup.card_mul_index (K.subgroupOf (T ⊔ O))
    rw [Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv, hKc, hcard] at h1
    have h2 : (K.subgroupOf (T ⊔ O)).index = Nat.card O :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    rw [h2]
    obtain ⟨m, hm⟩ := Nat.coprime_two_left.1 hO
    omega
  obtain ⟨o, ho, hSo⟩ := exists_conj_eq_of_sylow hTN hT hO (hK'.toSylow hidx)
  refine ⟨o, ho, ?_⟩
  rw [← hSo, IsPGroup.toSylow_coe, subgroupOf_map_subtype, inf_eq_left.2 hK]

end Sylow

section Start

variable {G : Type} [Group G] [Finite G] {L Q : Subgroup G} {n : ℕ}
  {θ : L ≃* alternatingGroup (Fin n)} {z : G}

theorem cover_of_N0Data (c : Config G L Q n θ z) {T : Subgroup G} (hT : N0Data θ c.hn8 z T)
    (hTp : IsPGroup 2 T) (M : GL (Fin 3) (ZMod 2)) :
    ∃ g ∈ KA L z T, ∀ v : Fin 3 → ZMod 2,
      g * epsV θ c.hn8 v * g⁻¹ = epsV θ c.hn8 ((M : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) := by
  set N := N0 θ c.hn8 z with hN
  set O := AltStdSec.oddCoreOf N with hO
  have hON : O ≤ N := Subgroup.map_subtype_le _
  have hOconj : ∀ g ∈ N, ∀ x ∈ O, g * x * g⁻¹ ∈ O := fun g hg x hx => conj_mem_oddCoreOf hg hx
  have hOodd : Nat.Coprime 2 (Nat.card O) := coprime_card_oddCoreOf N
  have hOord : ∀ x ∈ O, Odd (orderOf x) := by
    intro x hx
    have h1 : orderOf x ∣ Nat.card O := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : O)
      rwa [Subgroup.orderOf_mk] at this
    exact Odd.of_dvd_nat (Nat.coprime_two_left.1 hOodd) h1
  have hTN : T ≤ N := hT.le
  have hTO : T ≤ normalizer (O : Set G) := by
    intro t ht
    rw [mem_normalizer_iff]
    intro x
    refine ⟨fun hx => hOconj t (hTN ht) x hx, fun hx => ?_⟩
    have := hOconj t⁻¹ (inv_mem (hTN ht)) _ hx
    rwa [show t⁻¹ * (t * x * t⁻¹) * t⁻¹⁻¹ = x by group] at this
  have hzN : z ∈ N := Subgroup.le_normalizer (N0.z_mem_B0 c.hn8)
  have hEN : E θ c.hn8 ≤ N := le_sup_left.trans Subgroup.le_normalizer
  set κ := ModIso.kap θ c.hn8 M with hκ
  have hκL : κ ∈ L := ModIso.kap_mem_L θ c.hn8 M
  have hκN : κ ∈ N :=
    N0.mem_N0_of_mem_L c.hn8 c hκL fun i => ⟨_, ModIso.kap_conj_eps θ c.hn8 M i⟩
  have hκz : κ * z = z * κ := N0.comm_z_of_mem_L c hκL
  have hK : conjSub κ T ≤ T ⊔ O := by
    rintro _ ⟨t, ht, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact hT.normal κ hκN t ht
  have hKp : IsPGroup 2 (conjSub κ T) := hTp.map _
  have hKc : Nat.card (conjSub κ T) = Nat.card T :=
    card_map_of_injective (f := (MulAut.conj κ).toMonoidHom) (MulAut.conj κ).injective
  obtain ⟨o, ho, hKo⟩ := exists_conj_eq_of_le hTO hTp hOodd hK hKp hKc
  have hzK : z ∈ normalizer (conjSub o T : Set G) := by
    rw [← hKo, mem_normalizer_iff]
    intro x
    rw [mem_conjSub_iff', mem_conjSub_iff']
    have e : κ⁻¹ * (z * x * z⁻¹) * κ = z * (κ⁻¹ * x * κ) * z⁻¹ := by
      have hκz' : κ⁻¹ * z = z * κ⁻¹ := by
        calc κ⁻¹ * z = κ⁻¹ * (z * κ) * κ⁻¹ := by group
          _ = κ⁻¹ * (κ * z) * κ⁻¹ := by rw [hκz]
          _ = z * κ⁻¹ := by group
      calc κ⁻¹ * (z * x * z⁻¹) * κ = (κ⁻¹ * z) * x * (z⁻¹ * κ) := by group
        _ = (z * κ⁻¹) * x * (κ * z⁻¹) := by
            rw [hκz', show z⁻¹ * κ = κ * z⁻¹ by
              calc z⁻¹ * κ = z⁻¹ * (κ * z) * z⁻¹ := by group
                _ = z⁻¹ * (z * κ) * z⁻¹ := by rw [hκz]
                _ = κ * z⁻¹ := by group]
        _ = z * (κ⁻¹ * x * κ) * z⁻¹ := by group
    rw [e]
    exact mem_normalizer_iff.1 hT.norm _
  obtain ⟨c₀, hc₀O, hc₀z, hc₀T⟩ :=
    exists_cent_conj (z_mul_self c) (hOconj z hzN) hOord hT.norm ho hzK
  rw [← hKo] at hc₀T
  have hc₀N : c₀ ∈ N := hON hc₀O
  have hc₀C : c₀ ∈ centralizer ({z} : Set G) := mem_centralizer_singleton_iff.2 hc₀z
  have hc₀free : c₀ ∈ Lfree L z := mem_Lfree_of_N0_of_odd c ⟨hc₀N, hc₀C⟩ (hOord c₀ hc₀O)
  have hc₀E : ∀ v, c₀ * epsV θ c.hn8 v = epsV θ c.hn8 v * c₀ := by
    intro v
    set e := epsV θ c.hn8 v with he
    have heE : e ∈ E θ c.hn8 := epsV_mem_E θ c.hn8 v
    have hc₀NL : c₀ ∈ normalizer (L : Set G) :=
      AltStdCycTwo.cent_le_normalizer c.ot.std c.ot.cyc hc₀C
    have h1 : c₀ * e * c₀⁻¹ ∈ E θ c.hn8 :=
      ModIso.mem_E_of_mem_sup c ((mem_normalizer_iff.1 hc₀N e).1 (Subgroup.mem_sup_left heE))
        ((mem_normalizer_iff.1 hc₀NL e).1 (epsV_mem_L θ c.hn8 v))
    have h2 : c₀ * e * c₀⁻¹ * e⁻¹ ∈ E θ c.hn8 := mul_mem h1 (inv_mem heE)
    have h3 : c₀ * e * c₀⁻¹ * e⁻¹ ∈ O := by
      have : c₀ * e * c₀⁻¹ * e⁻¹ = c₀ * (e * c₀⁻¹ * e⁻¹) := by group
      rw [this]
      exact mul_mem hc₀O (hOconj e (hEN heE) _ (inv_mem hc₀O))
    have h4 : c₀ * e * c₀⁻¹ * e⁻¹ = 1 := by
      set x := c₀ * e * c₀⁻¹ * e⁻¹
      have hx2 : x ^ 2 = 1 := sq_eq_one_of_mem_E θ c.hn8 h2
      have hxo := hOord x h3
      have hd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact orderOf_eq_one_iff.1 h
      · rw [h] at hxo
        exact absurd hxo (by decide)
    calc c₀ * e = c₀ * e * c₀⁻¹ * e⁻¹ * (e * c₀) := by group
      _ = e * c₀ := by rw [h4, one_mul]
  refine ⟨c₀⁻¹ * κ, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩, fun v => ?_⟩
  · rw [mem_normalizer_iff]
    intro t
    have e : c₀⁻¹ * κ * t * (c₀⁻¹ * κ)⁻¹ = c₀⁻¹ * (κ * t * κ⁻¹) * c₀ := by group
    rw [e, ← inv_inv c₀, ← mem_conjSub_iff', inv_inv, hc₀T, mem_conjSub_iff']
    rw [show κ⁻¹ * (κ * t * κ⁻¹) * κ = t by group]
  · rw [mem_centralizer_singleton_iff]
    have hc₀z' : c₀⁻¹ * z = z * c₀⁻¹ := by
      calc c₀⁻¹ * z = c₀⁻¹ * (z * c₀) * c₀⁻¹ := by group
        _ = c₀⁻¹ * (c₀ * z) * c₀⁻¹ := by rw [hc₀z]
        _ = z * c₀⁻¹ := by group
    calc c₀⁻¹ * κ * z = c₀⁻¹ * (κ * z) := by group
      _ = c₀⁻¹ * (z * κ) := by rw [hκz]
      _ = (c₀⁻¹ * z) * κ := by group
      _ = z * (c₀⁻¹ * κ) := by rw [hc₀z']; group
  · exact mul_mem (inv_mem hc₀free) (Subgroup.mem_sup_left hκL)
  · have e : c₀⁻¹ * κ * epsV θ c.hn8 v * (c₀⁻¹ * κ)⁻¹ =
        c₀⁻¹ * (κ * epsV θ c.hn8 v * κ⁻¹) * c₀ := by group
    rw [e, hκ, kap_conj_epsV, mul_assoc, ← hc₀E, ← mul_assoc, inv_mul_cancel, one_mul]

theorem levelDatum_of_N0Data (c : Config G L Q n θ z) {T : Subgroup G}
    (hT : N0Data θ c.hn8 z T) (φ : T ≃* Multiplicative (Fin 3 → ZMod 4)) :
    LevelDatum θ c.hn8 z 2 T := by
  let φ' : T ≃* Multiplicative (Fin 3 → ZMod (2 ^ 2)) := φ
  have hTc : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := fun x hx y hy => comm_of_coords φ' hx hy
  have hTcard : Nat.card T = 2 ^ 6 := card_of_coords φ'
  have hTp : IsPGroup 2 T := IsPGroup.of_card hTcard
  have hsq : ∀ e ∈ E θ c.hn8, ∃ x ∈ T, x ^ 2 = e := by
    intro e he
    obtain ⟨x, rfl⟩ := exists_el_eq φ' (hT.E_le he)
    have h2 : el φ' x ^ 2 = 1 := sq_eq_one_of_mem_E θ c.hn8 he
    rw [← el_nsmul, el_eq_one_iff] at h2
    have hx : ∀ i, ∃ b : ZMod 2, x i = 2 ^ (2 - 1) * (b.val : ZMod (2 ^ 2)) := by
      intro i
      refine (Homo.two_mul_eq_zero_iff (by norm_num) (x i)).1 ?_
      have := congrFun h2 i
      simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.zero_apply] using this
    choose b hb using hx
    refine ⟨el φ' (fun i => ((b i).val : ZMod (2 ^ 2))), el_mem φ' _, ?_⟩
    rw [← el_nsmul]
    congr 1
    funext i
    rw [hb i, Pi.smul_apply, nsmul_eq_mul]
    norm_num
  obtain ⟨ι, hι⟩ := coords_of_sq (ecoords_iotaE θ c.hn8) (A' := T) hTc hsq
    (by rw [hTcard, card_E]; norm_num)
  have hι2 : ECoords θ c.hn8 2 T ι := hι
  have hcov := cover_of_N0Data c hT hTp
  have hzT : ∀ a ∈ T, z * a * z⁻¹ ∈ T := fun a ha => (mem_normalizer_iff.1 hT.norm a).1 ha
  have hΓ : ∀ a ∈ T, a * (z * a * z⁻¹) ∈ E θ c.hn8 := by
    intro a ha
    rw [← hT.cent]
    refine Subgroup.mem_inf.2 ⟨mul_mem ha (hzT a ha), ?_⟩
    rw [mem_centralizer_singleton_iff]
    have hcomm := hTc a ha _ (hzT a ha)
    have hzz := z_mul_self c
    have hzi := z_inv c
    calc a * (z * a * z⁻¹) * z = a * z * a := by group
      _ = (z * z) * a * z⁻¹ * a := by rw [hzz, one_mul, hzi]
      _ = z * ((z * a * z⁻¹) * a) := by group
      _ = z * (a * (z * a * z⁻¹)) := by rw [hcomm]
  have hcov' : ∀ M : GL (Fin 3) (ZMod 2), ∃ g ∈ normalizer (T : Set G) ⊓ centralizer ({z} : Set G),
      ∀ v, g * epsV θ c.hn8 v * g⁻¹ = epsV θ c.hn8 ((M : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) :=
    fun M => by
      obtain ⟨g, hg, hgv⟩ := hcov M
      exact ⟨g, hg.1, hgv⟩
  rcases zact_of_M1 hι2 hzT hΓ (x2 := x2G) (y2 := y2G) M1 hcov' with h1 | h1
  · exact ⟨le_rfl, hT.E_le, ⟨ι, hι2.toAdd_eps⟩, Or.inl h1, hcov⟩
  · exfalso
    have hle : T ≤ E θ c.hn8 := by
      intro a ha
      rw [← hT.cent]
      refine Subgroup.mem_inf.2 ⟨ha, ?_⟩
      rw [mem_centralizer_singleton_iff]
      have h2 : z * a * z⁻¹ = a := by
        rw [h1 a ha, show (2 : ℕ) ^ (2 - 1) = 2 by norm_num, sq]
        group
      calc a * z = z * a * z⁻¹ * z := by rw [h2]
        _ = z * a := by group
    have := Subgroup.card_le_of_le hle
    rw [hTcard, card_E] at this
    norm_num at this

theorem g2Start_holds : G2Start := by
  intro G _ _ L Q n θ z c T hT hφ
  obtain ⟨φ⟩ := hφ
  exact levelDatum_of_N0Data c hT φ

end Start

end CFSG.OddStandard.AltStdSmall4.G2
