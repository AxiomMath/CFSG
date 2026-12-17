module

public import CFSG.GroupTheory.BurnsideNormalComplement
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitBasic
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitDefs
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup
open scoped commutatorElement

variable {X : Type*} [Group X] [Finite X] {Z A : Subgroup X} [Z.Normal]
variable {G : Type*} [Group G] [Finite G] {π : X →* G}

private theorem conj_mem_map_of_characteristic {H : Type*} [Group H] {N : Subgroup H} [N.Normal]
    {K : Subgroup N} [hK : K.Characteristic] (h : H) {c : H} (hc : c ∈ K.map N.subtype) :
    h * c * h⁻¹ ∈ K.map N.subtype := by
  obtain ⟨k, hk, rfl⟩ := hc
  have h1 : (MulAut.conjNormal h k : N) ∈ K := by
    have hfix := hK.fixed (MulAut.conjNormal h).symm
    rw [← hfix]
    change ((MulAut.conjNormal h).symm (MulAut.conjNormal h k)) ∈ K
    rw [MulEquiv.symm_apply_apply]
    exact hk
  refine ⟨_, h1, ?_⟩
  show ((MulAut.conjNormal h k : N) : H) = h * (k : H) * h⁻¹
  exact MulAut.conjNormal_apply h k

theorem lit_oddCore_quot (h : LitCtx Z A) (hπ : Function.Surjective π) (hk : π.ker = litP Z) :
    CFSG.oddCore G = ⊥ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Obar : Subgroup G := CFSG.oddCore G with hObardef
  have hObarnormal : Obar.Normal := by rw [hObardef]; infer_instance
  set L : Subgroup X := Obar.comap π with hLdef
  have hLnormal : L.Normal := by rw [hLdef]; infer_instance
  have hZL : Z ≤ L := by
    intro z hz
    rw [hLdef, Subgroup.mem_comap]
    have hzker : z ∈ π.ker := by
      rw [hk]
      exact Subgroup.mem_sup_left hz
    rw [MonoidHom.mem_ker] at hzker
    rw [hzker]
    exact Obar.one_mem
  have hZLcard : Nat.card (Z.subgroupOf L) = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZL).toEquiv, h.card_Z]
  have hLcard : Nat.card L = Nat.card (litP Z) * Nat.card Obar := by
    rw [hLdef, card_comap_of_surjective π hπ Obar, hk]
  have hZidx : ¬ 2 ∣ (Z.subgroupOf L).index := by
    have hcard : Nat.card (Z.subgroupOf L) * (Z.subgroupOf L).index = Nat.card L :=
      Subgroup.card_mul_index (Z.subgroupOf L)
    rw [hZLcard, hLcard, litP_card h, mul_assoc] at hcard
    have hidx : (Z.subgroupOf L).index = Nat.card (CFSG.oddCore X) * Nat.card Obar := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
      exact hcard
    rw [hidx]
    exact ((ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X).mul (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore G)).not_two_dvd_nat
  have hZP : IsPGroup 2 (Z.subgroupOf L) :=
    IsPGroup.of_card (n := 2) (by rw [hZLcard]; norm_num)
  have hSnorm : Subgroup.normalizer ((Z.subgroupOf L : Subgroup L) : Set L) ≤
      Subgroup.centralizer ((Z.subgroupOf L : Subgroup L) : Set L) := by
    intro g _
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    apply Subtype.ext
    change (z : X) * (g : X) = (g : X) * (z : X)
    have hzZ : (z : X) ∈ Z := hz
    exact h.central (z : X) hzZ (g : X)
  set S : Sylow 2 L := hZP.toSylow hZidx with hSdef
  have hScoe : (S : Subgroup L) = Z.subgroupOf L := IsPGroup.toSylow_coe hZP hZidx
  have hSnorm' : Subgroup.normalizer ((S : Subgroup L) : Set L) ≤
      Subgroup.centralizer ((S : Subgroup L) : Set L) := by
    rw [hScoe]; exact hSnorm
  obtain ⟨K, hKn, hKp, hKidx, huniq, hKchar, hKcomp, hKsup, hKinf, hKiso, hKcomm⟩ :=
    CFSG.GroupTheory.burnside_normal_complement S hSnorm'
  have hKidx4 : K.index = 4 := by rw [hKidx, hScoe, hZLcard]
  have : K.Characteristic := hKchar
  have hK'normal : (K.map L.subtype).Normal :=
    ⟨fun c hc x => conj_mem_map_of_characteristic x hc⟩
  have hK'card : Nat.card (K.map L.subtype) = Nat.card K :=
    Subgroup.card_map_of_injective L.subtype_injective
  have hK'odd : Odd (Nat.card (K.map L.subtype)) := by
    rw [hK'card]
    exact Nat.not_even_iff_odd.mp fun hEven => hKp (even_iff_two_dvd.mp hEven)
  have hK'le : K.map L.subtype ≤ CFSG.oddCore X := lit_le_oddCore X hK'normal hK'odd
  have hKcard : Nat.card K = Nat.card (CFSG.oddCore X) * Nat.card Obar := by
    have hcardK : Nat.card K * K.index = Nat.card L := Subgroup.card_mul_index K
    rw [hKidx4, hLcard, litP_card h] at hcardK
    rw [mul_assoc] at hcardK
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 4 by norm_num)
      (by rw [hcardK, mul_comm])
  have hKle : Nat.card K ≤ Nat.card (CFSG.oddCore X) := by
    have hdvd : Nat.card K ∣ Nat.card (CFSG.oddCore X) := by
      rw [← hK'card]
      exact Subgroup.card_dvd_of_le hK'le
    have : Nonempty (CFSG.oddCore X) := ⟨1⟩
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hObar_le : Nat.card Obar ≤ 1 := by
    have hmul : Nat.card (CFSG.oddCore X) * Nat.card Obar ≤
        Nat.card (CFSG.oddCore X) * 1 := by
      rw [mul_one, ← hKcard]; exact hKle
    have : Nonempty (CFSG.oddCore X) := ⟨1⟩
    exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos
  have hObar_one : Nat.card Obar = 1 := by
    have hpos : 0 < Nat.card Obar := by
      have : Nonempty Obar := ⟨1⟩
      exact Nat.card_pos
    exact le_antisymm hObar_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos))
  exact Subgroup.card_eq_one.mp hObar_one

end CFSG.OddStandard.HigherRank.YamadaG23
