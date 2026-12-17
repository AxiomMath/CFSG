module

public import CFSG.Milestones.OO_odd_order_solvable
public import CFSG.LocalAnalysis.ComponentInitial.SmallGroupFacts

public section

namespace CFSG.ComponentClassification.SimpleEvenOrder

theorem nonabelian_simple_even {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : Even (Nat.card G) ∧ ∃ x : G, orderOf x = 2 := by
  have heven : Even (Nat.card G) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (CFSG.LocalAnalysis.ComponentInitial.solvable_simple_abelian
      (CFSG.Milestones.odd_order_solvable hodd) a b)
  refine ⟨heven, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp heven)

end CFSG.ComponentClassification.SimpleEvenOrder

end

namespace CFSG.GH74.GLS.Prop27
open CFSG
open Subgroup

end CFSG.GH74.GLS.Prop27

namespace CFSG.OddStandard.SmallF3.HypA2
open Subgroup

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.P720c2.quasisimple_pPrimeCore_eq_bot {K : Type} [Group K] [Finite K] (hK : IsQuasisimple K)
    (hZ : IsPGroup 2 ↥(center K)) : pPrimeCore 2 K = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsPerfect K := hK.1
  have : Nontrivial (K ⧸ center K) := hK.2.1.toNontrivial
  have : Nontrivial K := (QuotientGroup.mk'_surjective (center K)).nontrivial
  have hOcenter : pPrimeCore 2 K ≤ center K := by
    let O : Subgroup K := pPrimeCore 2 K
    let Z : Subgroup K := center K
    let π : K →* K ⧸ Z := QuotientGroup.mk' Z
    let Obar : Subgroup (K ⧸ Z) := O.map π
    have hObarNormal : Obar.Normal :=
      (inferInstance : O.Normal).map π (QuotientGroup.mk'_surjective Z)
    have hsimple : IsSimpleGroup (K ⧸ Z) := hK.2.1
    rcases (haveI := hObarNormal; hsimple.eq_bot_or_eq_top_of_normal Obar) with hbot | htop
    · intro x hx
      have hxmap : π x ∈ Obar := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hbot] at hxmap
      exact (QuotientGroup.eq_one_iff (N := Z) x).mp (Subgroup.mem_bot.mp hxmap)
    · exfalso
      have hcom : Z ⊔ O = ⊤ := by
        calc Z ⊔ O = Subgroup.comap π Obar := (QuotientGroup.comap_map_mk' Z O).symm
          _ = Subgroup.comap π (⊤ : Subgroup (K ⧸ Z)) := by rw [htop]
          _ = ⊤ := by simp
      have hOZ : O ⊔ Z = ⊤ := by simpa [sup_comm] using hcom
      have : IsMulCommutative ↥Z := by
        change IsMulCommutative ↥(center K)
        infer_instance
      have hleO : _root_.commutator K ≤ O :=
        (inferInstance : O.Normal).commutator_le_of_self_sup_commutative_eq_top hOZ
      have hOeq : O = ⊤ := by
        rw [hK.1.commutator_eq_top] at hleO
        exact eq_top_iff.mpr hleO
      have hOodd : Odd (Nat.card O) :=
        Nat.coprime_two_left.mp
          (by simpa [O] using (CFSG.pPrimeCore_coprime_card (p := 2) (G := K)))
      have hcard : Nat.card O = Nat.card K := by
        rw [hOeq]
        exact Subgroup.card_top
      have hKodd : Odd (Nat.card K) := hcard ▸ hOodd
      have hsolv : Group.IsSolvable K := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hKodd
      exact Group.IsPerfect.not_isSolvable (G := K) hsolv
  have hO2 : IsPGroup 2 ↥(pPrimeCore 2 K) := hZ.to_le hOcenter
  have hOodd : Odd (Nat.card ↥(pPrimeCore 2 K)) :=
    Nat.coprime_two_left.mp (CFSG.pPrimeCore_coprime_card (p := 2) (G := K))
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2) (G := ↥(pPrimeCore 2 K))).mp hO2
  have hn0 : n = 0 := by
    by_contra h
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 h
    have hdvd : 2 ∣ Nat.card ↥(pPrimeCore 2 K) := by rw [hn]; exact h2
    exact (Nat.not_even_iff_odd.mpr hOodd) (even_iff_two_dvd.mpr hdvd)
  rw [hn0, pow_zero] at hn
  exact Subgroup.card_eq_one.mp hn

end CFSG.OddStandard.SmallF3.HypA2

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem kds_two_dvd_card {L : Type} [Group L] [Finite L]
    (hQ : CFSG.Open.IsQuasisimple L) : 2 ∣ Nat.card L := by
  by_contra h
  have hodd : Odd (Nat.card L) := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)
  have : Group.IsSolvable L := CFSG.Milestones.odd_order_solvable hodd
  obtain ⟨hc, hs⟩ := hQ
  have : Nontrivial L := (QuotientGroup.mk'_surjective (Subgroup.center L)).nontrivial
  have : Group.IsPerfect L := ⟨hc⟩
  exact Group.IsPerfect.not_isSolvable L ‹_›

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThree.PartOne.FOC

public theorem exists_involution_of_isQuasisimple {Q : Type*} [Group Q] [Finite Q]
    (hQ : CFSG.IsQuasisimple Q) : ∃ t : Q, orderOf t = 2 := by
  obtain ⟨-, hs, hnab⟩ := hQ
  have := hs
  have heven := (CFSG.ComponentClassification.SimpleEvenOrder.nonabelian_simple_even hnab).1
  obtain ⟨k, hk⟩ := Subgroup.card_quotient_dvd_card (Subgroup.center Q)
  have h2 : 2 ∣ Nat.card Q := by
    rw [hk]
    exact Dvd.dvd.mul_right (even_iff_two_dvd.mp heven) k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_prime_orderOf_dvd_card' 2 h2

end CFSG.RankThree.PartOne.FOC
