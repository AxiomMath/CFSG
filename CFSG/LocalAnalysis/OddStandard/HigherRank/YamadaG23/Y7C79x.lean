module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Y54
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Y7Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup CFSG.Open CFSG.OddStandard.HigherRank.G2Three
  CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

theorem y7c_JF_le_L (s : Setting3 G L) : JF s ≤ L := by
  rw [JF]
  exact (sd_commutator_self_le (normIn L s.fr.F)).trans inf_le_left

theorem y7c_JF_comm_t (s : Setting3 G L) : ∀ _j ∈ JF s, _j * s.t = s.t * _j :=
  fun _j hj => s3_comm_t_of_mem_L s (y7c_JF_le_L s hj)

theorem y7c_JF_le_K7 (s : Setting3 G L) : JF s ≤ K7 s := by
  rw [K7]
  refine le_trans ?_ (le_iSup₂_of_le (1 : G) (Subgroup.one_mem _) le_rfl)
  intro j hj
  rw [conjSub, Subgroup.mem_map]
  exact ⟨j, Subgroup.mem_sup_left hj, by simp⟩

theorem y7c_JF_norm_F (s : Setting3 G L) : ∀ x ∈ JF s, ∀ f ∈ s.fr.F, x * f * x⁻¹ ∈ s.fr.F := by
  intro x hx f hf
  have hxN : x ∈ normIn L s.fr.F := sd_commutator_self_le (normIn L s.fr.F) hx
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.mem_inf.mp hxN).2 f).mp hf

theorem y7c_card_JF {s : Setting3 G L} {e : Setting3.Ext s} (hH : F33Hyp s e) :
    Nat.card ↥(JF s) = 1344 := by
  have hN : normIn L s.fr.F = JF s := by
    have h := hH.hLF.fact18.2.2.2.2.2.2.1.1
    rw [f3_zL_eq_bot hH, sup_bot_eq] at h
    show normIn L s.fr.F = ⁅normIn L s.fr.F, normIn L s.fr.F⁆
    exact h
  rw [← hN]
  exact y54_card_N hH

theorem y7c_exists_order7 {s : Setting3 G L} {e : Setting3.Ext s} (hH : F33Hyp s e) :
    ∃ x ∈ JF s, x ^ 7 = 1 ∧ x ≠ 1 := by
  have h7 : 7 ∣ Nat.card ↥(JF s) := by rw [y7c_card_JF hH]; norm_num
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥(JF s)) 7 h7
  refine ⟨(x : G), x.2, ?_, ?_⟩
  · have h : x ^ 7 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    simpa using congrArg (Subtype.val) h
  · intro hxG
    have hxsub : x = 1 := Subtype.ext hxG
    rw [hxsub, orderOf_one] at hx
    omega

theorem y7c_order7_not_cent {s : Setting3 G L} {e : Setting3.Ext s} (hH : F33Hyp s e) {x : G}
    (hx : x ∈ JF s) (hx7 : x ^ 7 = 1) (hx1 : x ≠ 1) : ∃ f ∈ s.fr.F, x * f * x⁻¹ ≠ f := by
  by_contra h
  push Not at h
  have hxL : x ∈ L := y7c_JF_le_L s hx
  have h1 : ∀ f ∈ s.fr.F, x * f = f * x := by
    intro f hf
    calc x * f = x * f * x⁻¹ * x := by group
      _ = f * x := by rw [h f hf]
  have hxF : x ∈ s.fr.F := by
    rw [← y54_centIn_L_F hH]
    exact Subgroup.mem_inf.mpr
      ⟨hxL, Subgroup.mem_centralizer_iff.mpr (fun f hf => (h1 f hf).symm)⟩
  have hx2 : x ^ 2 = 1 := y54_F_sq hH x hxF
  have h1 : orderOf x = 1 := by
    have hd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx2
    have hd7 : orderOf x ∣ 7 := orderOf_dvd_iff_pow_eq_one.mpr hx7
    have hg := Nat.dvd_gcd hd hd7
    simpa using hg
  exact hx1 (orderOf_eq_one_iff.mp h1)

theorem y7c_centIn_M3_JF (c : Ctx5 G L) (hH : F33Hyp c.s c.e) :
    centIn (M3 c.s) (JF c.s) = ⊥ := by
  classical
  rw [Subgroup.eq_bot_iff_forall]
  intro m hm
  obtain ⟨hmM3, hmCent⟩ := Subgroup.mem_inf.mp hm
  obtain ⟨x, hxJ, hx7, hx1⟩ := y7c_exists_order7 hH
  have hnc := y7c_order7_not_cent hH hxJ hx7 hx1
  have hF8 : Nat.card ↥c.s.fr.F = 8 := by simpa using (y54_F_isE3 hH).2
  have hxL : x ∈ L := y7c_JF_le_L c.s hxJ
  have hxnormF : ∀ f ∈ c.s.fr.F, x * f * x⁻¹ ∈ c.s.fr.F := y7c_JF_norm_F c.s x hxJ
  have hxH : x ∈ c.s.H := by
    rw [Setting3.H]
    exact Subgroup.mem_centralizer_iff.mpr (fun h hh => by
      rw [Set.mem_singleton_iff] at hh
      subst hh
      exact (s3_comm_t_of_mem_L c.s hxL).symm)
  have hxN : x ∈ normIn c.s.H c.s.fr.F :=
    Subgroup.mem_inf.mpr ⟨hxH,
      (Subgroup.mem_inf.mp (sd_commutator_self_le (normIn L c.s.fr.F) hxJ)).2⟩
  have hxm : x * m * x⁻¹ = m := by
    have h2 : x * m = m * x := Subgroup.mem_centralizer_iff.mp hmCent x hxJ
    rw [h2, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨hNsub, hP⟩ := (y54_fact c hH).1.2.2.2
  let := hNsub
  obtain ⟨φ, hφ⟩ := hP
  let m₀ : ↥(M3 c.s) := ⟨m, hmM3⟩
  have heq := hφ x hxN m₀ m₀ hxm.symm
  have hfix :
      ((φ (QuotientGroup.mk' (c.s.fr.F.subgroupOf (M3 c.s)) m₀) : ↥c.s.fr.F) : G) = 1 :=
    y7c_order7_fpf hF8 hx7 hxnormF hnc
      (φ (QuotientGroup.mk' (c.s.fr.F.subgroupOf (M3 c.s)) m₀)).2 heq.symm
  have hpi := (MulEquiv.map_eq_one_iff φ).mp (Subtype.ext hfix)
  have hmF : m ∈ c.s.fr.F := by
    have h : m₀ ∈ (QuotientGroup.mk' (c.s.fr.F.subgroupOf (M3 c.s))).ker :=
      MonoidHom.mem_ker.mpr hpi
    rw [QuotientGroup.ker_mk', Subgroup.mem_subgroupOf] at h
    exact h
  exact y7c_order7_fpf hF8 hx7 hxnormF hnc hmF hxm

end CFSG.OddStandard.HigherRank.YamadaG23
