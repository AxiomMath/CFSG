module

public import CFSG.RankThree.PartTwo.Sec15.SimsBaumannCases
public import CFSG.GroupTheory.LocalCores.Components
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.GH74.GLS

variable {X : Type} [Group X] [Finite X]

private theorem sbred_pCore_quotient (Y : Type*) [Group Y] :
    CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y) = ⊥ := by
  set N : Subgroup Y := CFSG.pCore 2 Y with hN
  set K : Subgroup Y := (CFSG.pCore 2 (Y ⧸ N)).comap (QuotientGroup.mk' N) with hK
  have hKp : IsPGroup 2 K := by
    rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := (CFSG.pCore_isPGroup (G := Y ⧸ N) (p := 2)) ⟨_, hk⟩
    have h1 : k ^ 2 ^ a ∈ N := by
      have := congrArg Subtype.val ha
      simp only [Subgroup.coe_pow, Subgroup.coe_one] at this
      rwa [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    obtain ⟨b, hb⟩ := (CFSG.pCore_isPGroup (G := Y) (p := 2)) ⟨_, h1⟩
    refine ⟨a + b, Subtype.ext ?_⟩
    have := congrArg Subtype.val hb
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [pow_add, pow_mul]
    exact this
  have hKN : K ≤ N := le_sSup ⟨inferInstance, hKp⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
  have hy : y ∈ N := hKN hx
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hy

private theorem sbred_mem_of_pow {Y : Type*} [Group Y] (N : Subgroup Y) [N.Normal] {x d : Y}
    {n k : ℕ} (hn : Nat.Coprime n 2) (hx : x ^ n ∈ N) (hd : d ^ 2 ^ k ∈ N)
    (hxd : d⁻¹ * x ∈ N) : x ∈ N := by
  have h1 : (x : Y ⧸ N) = d := (QuotientGroup.eq.mpr hxd).symm
  have h2 : (x : Y ⧸ N) ^ n = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  have h3 : (x : Y ⧸ N) ^ 2 ^ k = 1 := by
    rw [h1, ← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hd
  have h4 : orderOf (x : Y ⧸ N) ∣ Nat.gcd n (2 ^ k) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
  rw [(Nat.Coprime.pow_right k hn).gcd_eq_one] at h4
  have h5 : (x : Y ⧸ N) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  exact (QuotientGroup.eq_one_iff x).mp h5

private theorem sbred_odd_of_centralizer {Y : Type*} [Group Y] [Finite Y]
    (hY : CFSG.pCore 2 Y = ⊥) {c : Y}
    (hc : c ∈ Subgroup.centralizer (oResidual 2 Y : Set Y)) : Nat.Coprime (orderOf c) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hLn : (oResidual 2 Y).Normal := GH74.Uniqueness.SU.SU4.normal_oResidual Y
  have hCn : (Subgroup.centralizer (oResidual 2 Y : Set Y)).Normal :=
    normal_centralizer_of_normal (oResidual 2 Y)
  set C := Subgroup.centralizer (oResidual 2 Y : Set Y)
  have hp : IsPGroup 2 (Y ⧸ oResidual 2 Y) := by
    intro g
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨a, ha⟩ := sbred_exists_pow_mem y
    exact ⟨a, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ha⟩
  have : Group.IsNilpotent (Y ⧸ oResidual 2 Y) := hp.isNilpotent
  let f : C →* Y ⧸ oResidual 2 Y := (QuotientGroup.mk' (oResidual 2 Y)).comp C.subtype
  have hker : f.ker ≤ Subgroup.center C := by
    intro x hx
    have hxL : (x : Y) ∈ oResidual 2 Y := by
      rw [MonoidHom.mem_ker] at hx
      exact (QuotientGroup.eq_one_iff _).mp hx
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp g.2) x hxL).symm
  have : Group.IsNilpotent C := Subgroup.isNilpotent_of_ker_le_center f hker
  by_contra hodd
  have h2 : 2 ∣ orderOf c := by
    rw [Nat.coprime_two_right, Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
    exact hodd
  have heo : orderOf (c ^ (orderOf c / 2)) = 2 := orderOf_pow_orderOf_div (orderOf_pos c).ne' h2
  have heC : c ^ (orderOf c / 2) ∈ C := C.pow_mem hc _
  have he'o : orderOf (⟨c ^ (orderOf c / 2), heC⟩ : C) = 2 := by
    rw [Subgroup.orderOf_mk]
    exact heo
  have hz : IsPGroup 2 (Subgroup.zpowers (⟨c ^ (orderOf c / 2), heC⟩ : C)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, he'o, pow_one])
  obtain ⟨P, hP⟩ := hz.exists_le_sylow
  have hPC : P.map C.subtype ≤ CFSG.pCore 2 Y := Sylow.map_le_pCore hCn inferInstance 2 P
  rw [hY] at hPC
  have hmem : c ^ (orderOf c / 2) ∈ P.map C.subtype :=
    ⟨⟨c ^ (orderOf c / 2), heC⟩, hP (Subgroup.mem_zpowers _), rfl⟩
  have he1 : c ^ (orderOf c / 2) = 1 := Subgroup.mem_bot.mp (hPC hmem)
  rw [he1, orderOf_one] at heo
  exact absurd heo (by norm_num)

theorem isTwoReducedIn_W315 (hq : CFSG.IsQuasisimple ↥(oResidual 2 (X ⧸ CFSG.pCore 2 X)))
    (hWL : ⁅W315 X, oResidual 2 X⁆ ≠ ⊥) :
    CFSG.Quasithin.IsTwoReducedIn ⊤ (W315 X) := by
  have hWn : (W315 X).Normal := sbred_omegaOneCenterOf_normal (CFSG.pCore 2 X)
  refine ⟨le_top, (Subgroup.normalizer_eq_top_iff.mpr hWn).ge,
    sbred_isElemAbelian (CFSG.pCore 2 X), ?_⟩
  intro D _ hDN hD
  have hDn : D.Normal := Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp hDN)
  have hCWn : (Subgroup.centralizer (W315 X : Set X)).Normal := normal_centralizer_of_normal _
  have hQC : CFSG.pCore 2 X ≤ Subgroup.centralizer (W315 X : Set X) := by
    intro q hq'
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact ((Subgroup.mem_centralizer_iff.mp (sbred_omegaOneCenterOf_le _ hw).2) q hq').symm
  have hLC : ¬ oResidual 2 X ≤ Subgroup.centralizer (W315 X : Set X) := by
    intro h
    refine hWL ?_
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr h
  have hLbn : (oResidual 2 (X ⧸ CFSG.pCore 2 X)).Normal := GH74.Uniqueness.SU.SU4.normal_oResidual _
  have hDb : (D.map (QuotientGroup.mk' (CFSG.pCore 2 X))).Normal :=
    hDn.map _ (QuotientGroup.mk'_surjective _)
  rcases CFSG.LocalCores.component_normal_subgroup
      (K := oResidual 2 (X ⧸ CFSG.pCore 2 X)) ⟨hq, hLbn.isSubnormal⟩ hDb with h | h
  ·
    exfalso
    refine hLC ?_
    rw [oResidual, Subgroup.closure_le]
    intro x hx
    have hxL : QuotientGroup.mk' (CFSG.pCore 2 X) x ∈ oResidual 2 (X ⧸ CFSG.pCore 2 X) :=
      Subgroup.subset_closure (Nat.Coprime.coprime_dvd_left (orderOf_map_dvd _ x) hx)
    obtain ⟨d, hd, hdx⟩ := Subgroup.mem_map.mp (h hxL)
    obtain ⟨k, hk⟩ := hD d hd
    have hdx' : (d : X ⧸ CFSG.pCore 2 X) = x := hdx
    exact sbred_mem_of_pow _ hx (by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _) hk
      (hQC (QuotientGroup.eq.mp hdx'))
  ·
    intro d hd
    obtain ⟨k, hk⟩ := hD d hd
    rw [Subgroup.commutator_comm] at h
    have hDc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    have hodd := sbred_odd_of_centralizer (sbred_pCore_quotient X)
      (hDc (Subgroup.mem_map_of_mem (QuotientGroup.mk' (CFSG.pCore 2 X)) hd))
    have hdr : d ^ orderOf (QuotientGroup.mk' (CFSG.pCore 2 X) d) ∈ CFSG.pCore 2 X := by
      have h1 : (QuotientGroup.mk' (CFSG.pCore 2 X)) (d ^ orderOf
          (QuotientGroup.mk' (CFSG.pCore 2 X) d)) = 1 := by
        rw [map_pow, pow_orderOf_eq_one]
      exact (QuotientGroup.eq_one_iff _).mp h1
    exact sbred_mem_of_pow _ hodd (hQC hdr) hk (by simp)

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann
