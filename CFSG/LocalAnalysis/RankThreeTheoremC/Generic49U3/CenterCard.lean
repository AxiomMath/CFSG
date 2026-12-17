module

public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

open Subgroup

theorem card_center_of_nonabelian_card_p_cube {p : ℕ} [hp : Fact p.Prime] {T : Type*}
    [Group T] (hc : Nat.card T = p ^ 3) (hnc : ¬ IsMulCommutative T) :
    Nat.card (center T) = p := by
  have hTp : IsPGroup p T := IsPGroup.of_card hc
  have hfin : Finite T :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.out.ne_zero)
  have hgt : 1 < Nat.card T := by
    rw [hc]
    exact one_lt_pow₀ hp.out.one_lt (by norm_num)
  have hnt : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp hgt
  have hZnt : Nontrivial (center T) := hTp.center_nontrivial
  have h1 : 1 < Nat.card (center T) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  have hdvd : Nat.card (center T) ∣ p ^ 3 := hc ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  interval_cases i
  · rw [pow_zero] at hci
    omega
  · simpa using hci
  · exfalso
    have hq : Nat.card (T ⧸ center T) = p := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (center T)
      rw [hc, hci] at h
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2)
      rw [← h]
      ring
    have : IsCyclic (T ⧸ center T) := isCyclic_of_prime_card hq
    exact hnc (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (center T)) (by rw [QuotientGroup.ker_mk']))
  · exfalso
    have htop : center T = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hci, hc])
    have hall : ∀ a : T, a ∈ center T := fun a => by
      rw [htop]
      exact mem_top a
    exact hnc ⟨⟨fun a b => (mem_center_iff.mp (hall a) b).symm⟩⟩

theorem card_inf_centralizer_of_nonabelian_card_p_cube {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] {T : Subgroup G} (hcard : Nat.card T = p ^ 3) (hnc : ¬ IsMulCommutative T) :
    Nat.card (T ⊓ Subgroup.centralizer (T : Set G) : Subgroup G) = p := by
  have hmap : (center ↥T).map T.subtype = T ⊓ Subgroup.centralizer (T : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      refine Subgroup.mem_inf.mpr ⟨y.2, ?_⟩
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      exact congrArg Subtype.val (mem_center_iff.mp hy ⟨h, hh⟩)
    · intro hx
      obtain ⟨hxT, hxC⟩ := Subgroup.mem_inf.mp hx
      refine Subgroup.mem_map.mpr ⟨⟨x, hxT⟩, ?_, rfl⟩
      rw [mem_center_iff]
      intro g
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC (g : G) g.2)
  rw [← hmap, Subgroup.card_map_of_injective T.subtype_injective]
  exact card_center_of_nonabelian_card_p_cube hcard hnc

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem exists_noncomm_commutator_central {p : ℕ} [Fact p.Prime] {A : Subgroup G}
    (hcard : Nat.card A = p ^ 3) (hnc : ¬ IsMulCommutative A) :
    ∃ s ∈ A, ∃ t ∈ A, s * t * s⁻¹ * t⁻¹ ≠ 1 ∧
      ∀ u ∈ A, u * (s * t * s⁻¹ * t⁻¹) = (s * t * s⁻¹ * t⁻¹) * u := by
  have hpair : ∃ s t : A, s * t ≠ t * s := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨fun a b => hcon a b⟩⟩
  obtain ⟨s, t, hst⟩ := hpair
  have hZc : Nat.card (center A) = p := card_center_of_nonabelian_card_p_cube hcard hnc
  have hq : Nat.card (A ⧸ center A) = p ^ 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (center A)
    rw [hcard, hZc] at h
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    rw [← h]
    ring
  have hQcomm : IsMulCommutative (A ⧸ center A) := IsPGroup.isMulCommutative_of_card_eq_prime_sq hq
  have hcomm : s * t * s⁻¹ * t⁻¹ ∈ center A := by
    rw [← QuotientGroup.eq_one_iff]
    have h : (QuotientGroup.mk s : A ⧸ center A) * QuotientGroup.mk t =
        QuotientGroup.mk t * QuotientGroup.mk s := hQcomm.is_comm.comm _ _
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [h]
    group
  have hw1 : s * t * s⁻¹ * t⁻¹ ≠ 1 := by
    intro h
    apply hst
    calc s * t = (s * t * s⁻¹ * t⁻¹) * (t * s) := by group
      _ = t * s := by rw [h, one_mul]
  refine ⟨(s : G), s.2, (t : G), t.2, fun h => hw1 (Subtype.ext h), ?_⟩
  intro u hu
  have := Subgroup.mem_center_iff.1 hcomm ⟨u, hu⟩
  exact (congrArg Subtype.val this)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
