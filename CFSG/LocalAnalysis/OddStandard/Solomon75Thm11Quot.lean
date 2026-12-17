module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Thm11KProd
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB5aOddQuotTools
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.GH74.GLS CFSG.ComponentClassification
  CFSG.ComponentClassification.CatalogueBPrimeJoin CFSG.ComponentClassification.GSThmB
  CFSG.ComponentClassification.UnbalancedLayer

variable {X : Type} [Group X] [Finite X] {N : Subgroup X} [N.Normal]

omit [Finite X] in
theorem exists_involution_lift_of_odd {M : Subgroup X} (hN : Odd (Nat.card N)) {sb : X ⧸ N}
    (hsb : sb ∈ M.map (QuotientGroup.mk' N)) (hsb2 : orderOf sb = 2) :
    ∃ s ∈ M, QuotientGroup.mk' N s = sb ∧ orderOf s = 2 := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hyM, hy⟩ := Subgroup.mem_map.1 hsb
  have hsq : sb ^ 2 = 1 := hsb2 ▸ pow_orderOf_eq_one sb
  have hy2 : y ^ 2 ∈ N := by
    refine (QuotientGroup.eq_one_iff (y ^ 2)).1 ?_
    change QuotientGroup.mk' N (y ^ 2) = 1
    rw [map_pow, hy, hsq]
  obtain ⟨c, hc⟩ := hN
  have hmker : (y ^ 2) ^ Nat.card N = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard N hy2)
  have hπs : QuotientGroup.mk' N (y ^ Nat.card N) = sb := by
    rw [map_pow, hy, hc, pow_succ, pow_mul, hsq, one_pow, one_mul]
  have hs2 : (y ^ Nat.card N) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hmker]
  refine ⟨y ^ Nat.card N, Subgroup.pow_mem M hyM _, hπs, orderOf_eq_prime hs2 fun h1 => ?_⟩
  rw [h1, map_one] at hπs
  rw [← hπs] at hsb2
  simp at hsb2

theorem isTwoGenQuasi_of_isAhatIntr {t : X} {L : Subgroup X} (h : IsAhatIntr X t L) :
    IsTwoGenQuasi ↥L :=
  (isTwoGenQuasi_subgroupOf_iff h.1).1 (isPComponent_two_iff.1 h.2.2.1).2

theorem isTwoGenQuasi_of_isMLIntr {t : X} {M : Subgroup X} (h : IsMLIntr X t M) :
    IsTwoGenQuasi ↥M :=
  (isTwoGenQuasi_subgroupOf_iff h.1).1 (isPComponent_two_iff.1 h.2.1).2

theorem IsAhatIntr.map_odd (hN : Odd (Nat.card N)) {t : X} (ht : orderOf t = 2)
    {L : Subgroup X} (h : IsAhatIntr X t L) :
    IsAhatIntr (X ⧸ N) (QuotientGroup.mk' N t) (L.map (QuotientGroup.mk' N)) := by
  obtain ⟨hLC, htL, hpc, n, hn, hcov⟩ := h
  have hker := not_two_dvd_card_ker_mk'_of_odd hN
  have ht2 : t * t = 1 := by rw [← sq]; exact ht ▸ pow_orderOf_eq_one t
  have hcen := UnbalancedLayer.map_centralizer_eq hN ht2
  refine ⟨?_, Subgroup.mem_map_of_mem _ htL, ?_, n, hn, ?_⟩
  · rw [← hcen]
    exact Subgroup.map_mono hLC
  · have := OddQuot.isPComponent_map (QuotientGroup.mk' N) hker hLC hpc
    rwa [hcen] at this
  · obtain ⟨q⟩ := OddQuot.nonempty_quotient_pPrimeCore_equiv (QuotientGroup.mk' N) hker L
    exact IVK.Lifted32.Hyp.isDoubleCoverOfAlt_of_equiv q hcov

theorem IsMLIntr.map_odd (hN : Odd (Nat.card N)) {t : X} (ht : orderOf t = 2)
    {M : Subgroup X} (h : IsMLIntr X t M) :
    IsMLIntr (X ⧸ N) (QuotientGroup.mk' N t) (M.map (QuotientGroup.mk' N)) := by
  obtain ⟨hMC, hpc, htype, hcov⟩ := h
  have hker := not_two_dvd_card_ker_mk'_of_odd hN
  have ht2 : t * t = 1 := by rw [← sq]; exact ht ▸ pow_orderOf_eq_one t
  have hcen := UnbalancedLayer.map_centralizer_eq hN ht2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcen]
    exact Subgroup.map_mono hMC
  · have := OddQuot.isPComponent_map (QuotientGroup.mk' N) hker hMC hpc
    rwa [hcen] at this
  · obtain ⟨q⟩ := OddQuot.nonempty_quotient_pPrimeCore_equiv (QuotientGroup.mk' N) hker M
    rcases htype with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl ⟨q.symm.trans e⟩
    · exact Or.inr ⟨q.symm.trans e⟩
  · intro sb hsb hsb2
    obtain ⟨s, hsM, hπs, hs2⟩ := exists_involution_lift_of_odd hN hsb hsb2
    obtain ⟨J, hJ, hJcov⟩ := hcov s hsM hs2
    refine ⟨J.map (QuotientGroup.mk' N), ?_, ?_⟩
    · rw [← hπs]
      exact hJ.map_odd hN hs2
    · rw [← hπs]
      have hs2' : s * s = 1 := by rw [← sq]; exact hs2 ▸ pow_orderOf_eq_one s
      have hcens := UnbalancedLayer.map_centralizer_eq hN hs2'
      have h1 : J.map (QuotientGroup.mk' N) ≤
          ((M ⊓ cen s) ⊔ oddCoreOf (cen s)).map (QuotientGroup.mk' N) := Subgroup.map_mono hJcov
      rw [Subgroup.map_sup] at h1
      have hcens' : cen (QuotientGroup.mk' N s) = (cen s).map (QuotientGroup.mk' N) := hcens.symm
      have h2 : (oddCoreOf (cen s)).map (QuotientGroup.mk' N) =
          oddCoreOf (cen (QuotientGroup.mk' N s)) := by
        rw [hcens']
        exact OddQuot.map_oddCoreIn (QuotientGroup.mk' N) hker (cen s)
      rw [h2] at h1
      refine h1.trans (sup_le_sup_right ?_ _)
      exact le_inf (Subgroup.map_mono inf_le_left) (hcens ▸ Subgroup.map_mono inf_le_right)

theorem solomonThm11At_of_odd_quotient (hN : Odd (Nat.card N)) (h : SolomonThm11At (X ⧸ N)) :
    SolomonThm11At X := by
  intro t ht L hL
  have hπ := UnbalancedLayer.orderOf_mk_eq_two hN ht
  have hL' : IsAhatIntr (X ⧸ N) (QuotientGroup.mk' N t) (L.map (QuotientGroup.mk' N)) ∨
      IsMLIntr (X ⧸ N) (QuotientGroup.mk' N t) (L.map (QuotientGroup.mk' N)) :=
    hL.imp (fun h => h.map_odd hN ht) (fun h => h.map_odd hN ht)
  have hq : IsTwoGenQuasi ↥L := hL.elim isTwoGenQuasi_of_isAhatIntr isTwoGenQuasi_of_isMLIntr
  exact le_KProd_of_map_le_of_odd hN hq.1 (h _ hπ _ hL')

end CFSG.OddStandard.Solomon75

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement

public theorem l1_tTrick {X : Type} [Group X] [Finite X] {H D P V : Subgroup X} {t : X}
    (htH : t ∈ H) (ht2 : t * t = 1) (hVH : V ≤ H) (hDt : ∀ d ∈ D, d * t = t * d)
    (hPt : t ∈ normalizer (P : Set X)) (hPodd : Odd (Nat.card P)) (hVodd : Odd (Nat.card V))
    (hDV : D ≤ normalizer (V : Set X)) (hPV : ∀ c ∈ P, c * t = t * c → c ∈ V)
    (hF : IsComponent ((D.subgroupOf H).map (QuotientGroup.mk' (pPrimeCore 2 ↥H))))
    (hPF : (P.subgroupOf H).map (QuotientGroup.mk' (pPrimeCore 2 ↥H)) ≤
      normalizer (((D.subgroupOf H).map (QuotientGroup.mk' (pPrimeCore 2 ↥H)) :
        Subgroup (↥H ⧸ pPrimeCore 2 ↥H)) : Set (↥H ⧸ pPrimeCore 2 ↥H))) :
    (P.subgroupOf H).map (QuotientGroup.mk' (pPrimeCore 2 ↥H)) ≤
      centralizer (((D.subgroupOf H).map (QuotientGroup.mk' (pPrimeCore 2 ↥H)) :
        Subgroup (↥H ⧸ pPrimeCore 2 ↥H)) : Set (↥H ⧸ pPrimeCore 2 ↥H)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set π := QuotientGroup.mk' (pPrimeCore 2 ↥H) with hπ
  set F := (D.subgroupOf H).map π with hFdef
  set Vb := (V.subgroupOf H).map π with hVb
  obtain ⟨t', ht'⟩ : ∃ t' : ↥H, (t' : X) = t := ⟨⟨t, htH⟩, rfl⟩
  have htF : ∀ f ∈ F, π t' * f = f * π t' := by
    rintro _ ⟨d, hd, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [coe_mul, coe_mul, ht']
    exact (hDt _ hd).symm
  have hFV : F ≤ normalizer (Vb : Set _) := by
    rintro _ ⟨d, hd, rfl⟩
    have hdV : (d : X) ∈ normalizer (V : Set X) := hDV hd
    have hdN : d ∈ normalizer ((V.subgroupOf H : Subgroup ↥H) : Set ↥H) := by
      rw [mem_normalizer_iff]
      intro h
      rw [mem_subgroupOf, mem_subgroupOf, coe_mul, coe_mul, coe_inv]
      exact mem_normalizer_iff.mp hdV h
    exact le_normalizer_map π (mem_map_of_mem π hdN)
  have hVbodd : Odd (Nat.card Vb) := by
    refine Odd.of_dvd_nat ?_ (card_map_dvd _ π)
    rw [Nat.card_congr (subgroupOfEquivOfLe hVH).toEquiv]
    exact hVodd
  have hFVb : ∀ z ∈ F, z ∈ Vb → z = 1 := by
    have hO : pPrimeCore 2 (↥H ⧸ pPrimeCore 2 ↥H) = ⊥ := pPrimeCore_quotient_pPrimeCore_eq_bot 2
    have hRn : F ≤ normalizer ((F ⊓ Vb : Subgroup _) : Set _) := fun f hf =>
      LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (le_normalizer hf) (hFV hf)
    have hsub : (F ⊓ Vb).IsSubnormal :=
      Subgroup.IsSubnormal.step _ F inf_le_left hF.2
        ((normal_subgroupOf_iff_le_normalizer inf_le_left).mpr hRn)
    have hodd : Odd (Nat.card ↥(F ⊓ Vb)) := hVbodd.of_dvd_nat (card_dvd_of_le inf_le_right)
    have h1 := ComponentClassification.UnbalancedCorr.map_pPrimeCore_eq_inf_of_isSubnormal hsub
    have htop : (⊤ : Subgroup ↥(F ⊓ Vb)) ≤ pPrimeCore 2 ↥(F ⊓ Vb) := by
      refine le_sSup ⟨inferInstance, ?_⟩
      simpa using Nat.coprime_two_left.mpr hodd
    intro z hzF hzV
    have hz : z ∈ (pPrimeCore 2 ↥(F ⊓ Vb)).map (F ⊓ Vb).subtype :=
      ⟨⟨z, hzF, hzV⟩, htop (mem_top _), rfl⟩
    rw [h1, hO] at hz
    exact mem_bot.mp hz.2
  have hVC : ∀ v ∈ Vb, v ∈ normalizer (F : Set _) → v ∈ centralizer (F : Set _) := by
    intro v hv hvN
    rw [mem_centralizer_iff]
    intro f hf
    have h1 : v * f * v⁻¹ ∈ F := (mem_normalizer_iff.mp hvN f).mp hf
    have h2 : f * v⁻¹ * f⁻¹ ∈ Vb := (mem_normalizer_iff.mp (hFV hf) v⁻¹).mp (inv_mem hv)
    have hz : v * f * v⁻¹ * f⁻¹ = 1 := by
      refine hFVb _ (mul_mem h1 (inv_mem hf)) ?_
      rw [show v * f * v⁻¹ * f⁻¹ = v * (f * v⁻¹ * f⁻¹) by group]
      exact mul_mem hv h2
    calc f * v = (v * f * v⁻¹ * f⁻¹)⁻¹ * (v * f) := by group
      _ = v * f := by rw [hz, inv_one, one_mul]
  rintro _ ⟨p, hp, rfl⟩
  have hpP : (p : X) ∈ P := hp
  have hpN : π p ∈ normalizer (F : Set _) := hPF (mem_map_of_mem π hp)
  have htt : t' * t' = 1 := Subtype.ext (by rw [coe_mul, ht', coe_one]; exact ht2)
  have htP : ∀ x : ↥H, (x : X) ∈ P → ((t' * x * t'⁻¹ : ↥H) : X) ∈ P := fun x hx => by
    rw [coe_mul, coe_mul, coe_inv, ht']
    exact (mem_normalizer_iff.mp hPt x).mp hx
  obtain ⟨k, hk⟩ : ∃ k : ↥H, k = p⁻¹ * (t' * p * t'⁻¹) := ⟨_, rfl⟩
  have hkP : (k : X) ∈ P := by
    rw [hk, coe_mul, coe_inv]
    exact mul_mem (inv_mem hpP) (htP p hpP)
  have hkF : π k ∈ centralizer (F : Set _) := by
    rw [mem_centralizer_iff]
    intro f hf
    have h1 : π t' * f = f * π t' := htF f hf
    have hf2 : π p * f * (π p)⁻¹ ∈ F := (mem_normalizer_iff.mp hpN f).mp hf
    have h2 : π t' * (π p * f * (π p)⁻¹) = π p * f * (π p)⁻¹ * π t' := htF _ hf2
    have h1' : f * (π t')⁻¹ = (π t')⁻¹ * f := by
      calc f * (π t')⁻¹ = (π t')⁻¹ * (π t' * f) * (π t')⁻¹ := by group
        _ = (π t')⁻¹ * (f * π t') * (π t')⁻¹ := by rw [h1]
        _ = (π t')⁻¹ * f := by group
    rw [hk, map_mul, map_inv, map_mul, map_mul, map_inv]
    calc f * ((π p)⁻¹ * (π t' * π p * (π t')⁻¹))
        = (π p)⁻¹ * (π p * f * (π p)⁻¹ * π t') * π p * (π t')⁻¹ := by group
      _ = (π p)⁻¹ * (π t' * (π p * f * (π p)⁻¹)) * π p * (π t')⁻¹ := by rw [h2]
      _ = (π p)⁻¹ * π t' * π p * (f * (π t')⁻¹) := by group
      _ = (π p)⁻¹ * π t' * π p * ((π t')⁻¹ * f) := by rw [h1']
      _ = (π p)⁻¹ * (π t' * π p * (π t')⁻¹) * f := by group
  have hkodd : Odd (orderOf k) := by
    rw [← Subgroup.orderOf_coe]
    exact hPodd.of_dvd_nat (Subgroup.orderOf_dvd_natCard P hkP)
  obtain ⟨s, hs⟩ := hkodd
  obtain ⟨r, hr⟩ : ∃ r : ↥H, r = k ^ (s + 1) := ⟨_, rfl⟩
  have hrr : r * r = k := by
    rw [hr, ← pow_add, show s + 1 + (s + 1) = orderOf k + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have hσ : t' * (t' * p * t'⁻¹) * t'⁻¹ = p := by
    calc t' * (t' * p * t'⁻¹) * t'⁻¹ = (t' * t') * p * (t' * t')⁻¹ := by group
      _ = p := by rw [htt, one_mul, inv_one, mul_one]
  have htk : t' * k * t'⁻¹ = k⁻¹ := by
    rw [hk]
    calc t' * (p⁻¹ * (t' * p * t'⁻¹)) * t'⁻¹
        = (t' * p * t'⁻¹)⁻¹ * (t' * (t' * p * t'⁻¹) * t'⁻¹) := by group
      _ = (t' * p * t'⁻¹)⁻¹ * p := by rw [hσ]
      _ = (p⁻¹ * (t' * p * t'⁻¹))⁻¹ := by group
  have htr : t' * r * t'⁻¹ = r⁻¹ := by
    rw [hr, ← conj_pow, htk, inv_pow]
  have hpk : t' * p * t'⁻¹ = p * k := by
    rw [hk]
    group
  obtain ⟨c, hc⟩ : ∃ c : ↥H, c = p * r := ⟨_, rfl⟩
  have htc : c * t' = t' * c := by
    have h1 : t' * c * t'⁻¹ = c := by
      rw [hc]
      calc t' * (p * r) * t'⁻¹ = (t' * p * t'⁻¹) * (t' * r * t'⁻¹) := by group
        _ = p * (r * r) * r⁻¹ := by rw [hpk, htr, hrr]
        _ = p * r := by group
    calc c * t' = (t' * c * t'⁻¹) * t' := by rw [h1]
      _ = t' * c := by group
  have hcP : (c : X) ∈ P := by
    rw [hc, coe_mul, hr, coe_pow]
    exact mul_mem hpP (pow_mem hkP _)
  have hcV : (c : X) ∈ V := by
    refine hPV _ hcP ?_
    have h1 := congrArg Subtype.val htc
    rw [coe_mul, coe_mul, ht'] at h1
    exact h1
  have hcC : π c ∈ centralizer (F : Set _) :=
    hVC _ (mem_map_of_mem π (show c ∈ V.subgroupOf H from hcV))
      (hPF (mem_map_of_mem π (show c ∈ P.subgroupOf H from hcP)))
  have hrC : π r ∈ centralizer (F : Set _) := by
    rw [hr, map_pow]
    exact pow_mem hkF _
  have hpc : p = c * r⁻¹ := by
    rw [hc]
    group
  rw [hpc, map_mul, map_inv]
  exact mul_mem hcC (inv_mem hrC)

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.ComponentClassification.CatalogueBPrimeJoin
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem bc_comm_mem {H M J : Subgroup X} (hM : IsPCompIn 2 H M)
    (hJ : IsPCompIn 2 H J) (hne : M ≠ J) {m j : X} (hm : m ∈ M) (hj : j ∈ J) :
    ⁅m, j⁆ ∈ oddCoreOf M := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne' : M.subgroupOf H ≠ J.subgroupOf H := by
    intro h
    apply hne
    rw [Subgroup.subgroupOf_inj, inf_of_le_left hM.1, inf_of_le_left hJ.1] at h
    exact h
  obtain ⟨-, -, hcore, -⟩ :=
    (distinct_p_components_core_commutation 2 Nat.prime_two _ _ hM.2 hJ.2).2 hne'
  have hc : ⁅(⟨m, hM.1 hm⟩ : ↥H), (⟨j, hJ.1 hj⟩ : ↥H)⁆ ∈
      (pPrimeCore 2 ↥(M.subgroupOf H)).map (M.subgroupOf H).subtype :=
    (hcore.trans inf_le_left) (Subgroup.commutator_mem_commutator hm hj)
  obtain ⟨y, hy, hyeq⟩ := hc
  let e : ↥(M.subgroupOf H) ≃* ↥M := Subgroup.subgroupOfEquivOfLe hM.1
  have hey : e y ∈ pPrimeCore 2 ↥M := by
    rw [← pPrimeCore_map_iso 2 e]
    exact ⟨y, hy, rfl⟩
  refine ⟨e y, hey, ?_⟩
  change ((y : ↥H) : X) = ⁅m, j⁆
  exact congrArg Subtype.val hyeq

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.ComponentClassification.CatalogueBPrimeJoin
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem ctl_commutatorElement_mem {H M J : Subgroup X} (hM : IsPCompIn 2 H M)
    (hJ : IsPCompIn 2 H J) (hne : M ≠ J) {m j : X} (hm : m ∈ M) (hj : j ∈ J) :
    ⁅m, j⁆ ∈ pPrimeCoreOf 2 M := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne' : M.subgroupOf H ≠ J.subgroupOf H := by
    intro h
    apply hne
    rw [Subgroup.subgroupOf_inj, inf_of_le_left hM.1, inf_of_le_left hJ.1] at h
    exact h
  obtain ⟨-, -, hcore, -⟩ :=
    (distinct_p_components_core_commutation 2 Nat.prime_two _ _ hM.2 hJ.2).2 hne'
  have hc : ⁅(⟨m, hM.1 hm⟩ : ↥H), (⟨j, hJ.1 hj⟩ : ↥H)⁆ ∈
      (pPrimeCore 2 ↥(M.subgroupOf H)).map (M.subgroupOf H).subtype :=
    (hcore.trans inf_le_left) (Subgroup.commutator_mem_commutator hm hj)
  obtain ⟨y, hy, hyeq⟩ := hc
  let e : ↥(M.subgroupOf H) ≃* ↥M := Subgroup.subgroupOfEquivOfLe hM.1
  have hey : e y ∈ pPrimeCore 2 ↥M := by
    rw [← pPrimeCore_map_iso 2 e]
    exact ⟨y, hy, rfl⟩
  refine ⟨e y, hey, ?_⟩
  change ((y : ↥H) : X) = ⁅m, j⁆
  exact congrArg Subtype.val hyeq

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem mem_centralizerSection_map (φ : X ≃* X) (K M : Subgroup X) (x : X) :
    φ x ∈ centralizerSection (K.map φ.toMonoidHom) (M.map φ.toMonoidHom) ↔
      x ∈ centralizerSection K M := by
  show (φ x ∈ normalizer ((K.map φ.toMonoidHom : Subgroup X) : Set X) ∧
      φ x ∈ normalizer ((M.map φ.toMonoidHom : Subgroup X) : Set X) ∧
      ∀ k ∈ K.map φ.toMonoidHom, ⁅k, φ x⁆ ∈ M.map φ.toMonoidHom) ↔
    (x ∈ normalizer (K : Set X) ∧ x ∈ normalizer (M : Set X) ∧ ∀ k ∈ K, ⁅k, x⁆ ∈ M)
  rw [mem_normalizer_map_iff_aux, mem_normalizer_map_iff_aux]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h k hk
    have := h (φ k) ((mem_map_mulEquiv_iff_aux φ K k).2 hk)
    rw [← map_commutatorElement] at this
    exact (mem_map_mulEquiv_iff_aux φ M _).1 this
  · intro h k hk
    obtain ⟨k₀, hk₀, rfl⟩ := hk
    have h1 : ⁅φ.toMonoidHom k₀, φ x⁆ = φ ⁅k₀, x⁆ := (map_commutatorElement φ k₀ x).symm
    rw [h1]
    exact (mem_map_mulEquiv_iff_aux φ M _).2 (h k₀ hk₀)

end CFSG.OddStandard.Solomon75
