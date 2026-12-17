module

public import CFSG.Quasithin.Background.F1Models
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.RankThree.GF2n.Tim77.Tim77Lemma21

public theorem pCore_quot_bot (Y : Type) [Group Y] [Finite Y] :
    CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y) = ⊥ := by
  have : (CFSG.pCore 2 Y).Normal := CFSG.pCore_normal
  obtain ⟨K, hK⟩ : ∃ K : Subgroup Y,
      K = (CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y)).comap (QuotientGroup.mk' (CFSG.pCore 2 Y)) :=
    ⟨_, rfl⟩
  have hKn : K.Normal := by
    rw [hK]
    infer_instance
  have hKp : IsPGroup 2 K := by
    refine IsPGroup.iff_orderOf.mpr fun g => ?_
    obtain ⟨g, hg⟩ := g
    have hgbar : QuotientGroup.mk' (CFSG.pCore 2 Y) g ∈ CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y) := by
      rw [hK] at hg
      exact hg
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp
      (CFSG.pCore_isPGroup (p := 2) (G := Y ⧸ CFSG.pCore 2 Y))) ⟨_, hgbar⟩
    rw [Subgroup.orderOf_mk] at hk
    have hpow : (QuotientGroup.mk' (CFSG.pCore 2 Y) g) ^ (2 ^ k) = 1 := by
      rw [← hk]
      exact pow_orderOf_eq_one _
    have hgN : g ^ (2 ^ k) ∈ CFSG.pCore 2 Y := by
      have h1 : QuotientGroup.mk' (CFSG.pCore 2 Y) (g ^ (2 ^ k)) = 1 := by
        rw [map_pow]
        exact hpow
      exact (QuotientGroup.eq_one_iff _).mp h1
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp
      (CFSG.pCore_isPGroup (p := 2) (G := Y))) ⟨g ^ (2 ^ k), hgN⟩
    rw [Subgroup.orderOf_mk] at hj
    have hpow2 : (g ^ (2 ^ k)) ^ (2 ^ j) = 1 := by
      rw [← hj]
      exact pow_orderOf_eq_one _
    have hgord : orderOf g ∣ 2 ^ (k + j) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_add, pow_mul]
      exact hpow2
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgord
    exact ⟨i, by rw [Subgroup.orderOf_mk]; exact hi⟩
  have hKle : K ≤ CFSG.pCore 2 Y := le_sSup ⟨hKn, hKp⟩
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (CFSG.pCore 2 Y) z
  have hy : y ∈ K := by
    rw [hK]
    exact hz
  have hyN := hKle hy
  rw [Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff y).mpr hyN

end CFSG.RankThree.GF2n.Tim77.Tim77Lemma21

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.Quasithin
open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem eq_top_of_not_le_pCore {L : Subgroup G} (hperf : ⁅L, L⁆ = L)
    (hsimple : IsSimpleGroup (↥L ⧸ CFSG.pCore 2 ↥L)) {K : Subgroup ↥L} [K.Normal]
    (hnot : ¬ K ≤ CFSG.pCore 2 ↥L) : K = ⊤ := by
  let Kbar : Subgroup (↥L ⧸ CFSG.pCore 2 ↥L) := K.map (QuotientGroup.mk' (CFSG.pCore 2 ↥L))
  have : Kbar.Normal := Subgroup.Normal.map ‹_› _ (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Kbar with h | h
  · exfalso
    apply hnot
    intro x hx
    have hmem : QuotientGroup.mk' (CFSG.pCore 2 ↥L) x ∈ Kbar := ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
    exact hmem
  · have hall : ∀ x : ↥L, ∃ n ∈ K, ∃ p ∈ CFSG.pCore 2 ↥L, x = n * p := by
      intro x
      have hx : QuotientGroup.mk' (CFSG.pCore 2 ↥L) x ∈ Kbar := by rw [h]; trivial
      obtain ⟨n, hn, hnx⟩ := hx
      refine ⟨n, hn, n⁻¹ * x, ?_, by simp⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at hnx
      exact QuotientGroup.eq.1 hnx
    have hpg : IsPGroup 2 (↥L ⧸ K) := by
      intro y
      induction y using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨n, hn, p, hp, rfl⟩ := hall x
        obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥L)) ⟨p, hp⟩
        refine ⟨k, ?_⟩
        have hp1 : p ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
        have hn1 : (QuotientGroup.mk n : ↥L ⧸ K) = 1 := (QuotientGroup.eq_one_iff n).2 hn
        rw [QuotientGroup.mk_mul, hn1, one_mul, ← QuotientGroup.mk_pow, hp1]
        rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hperfL : Group.IsPerfect ↥L := Subgroup.isPerfect_iff.2 hperf
    have hperfQ : Group.IsPerfect (↥L ⧸ K) :=
      Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    have hsub : Subsingleton (↥L ⧸ K) := by
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      exact Group.IsPerfect.not_isNilpotent _ hpg.isNilpotent
    rw [eq_top_iff]
    intro x _
    exact (QuotientGroup.eq_one_iff x).1 (Subsingleton.elim _ _)

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
