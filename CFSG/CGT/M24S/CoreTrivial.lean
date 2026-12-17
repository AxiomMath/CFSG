module

public import CFSG.CGT.M24S.Components
public import CFSG.Holt.H78.Defs
import CFSG.Holt.H78.Bridge
import CFSG.Mathlib.Data.Nat.Factorial.Cast
import CFSG.Mathlib.GroupTheory.Perm.Sign

public section

namespace CFSG.CGT.M24S

open CFSG.Open CFSG.CGT.Timmesfeld75 CFSG.Holt.General CFSG.Holt.H78

section Steps

variable {G : Type} [Group G]

variable [Finite G] {T H : Subgroup G}

theorem componentStab_eq_top [IsSimpleGroup G] (hHolt : HoltTheorem1) (h : Hyp T H)
    (hL : LocalFacts T H) : componentStab T = ⊤ := by
  by_contra hM
  obtain ⟨S, hTS, -, z, hzT, hz1, hZ⟩ := hL.sylow
  have hSz : ∀ s ∈ (S : Subgroup G), s * z = z * s := fun s hs =>
    ((hZ z (hTS hzT)).mpr (Or.inr rfl) s hs).symm
  have hTrip := isHoltTriple_componentStab h hL (hTS hzT) hzT hz1 hSz
  have : FaithfulSMul G (G ⧸ componentStab T) :=
    CFSG.RankThree.PartTwo.Sec21.faithfulSMul_quotient_of_simple hM
  have : Nontrivial (G ⧸ componentStab T) := QuotientGroup.nontrivial_iff.mpr hM
  obtain ⟨D⟩ := hHolt G (G ⧸ componentStab T)
    (IsHoltTriple.isStarGroup hTrip (IsHoltTriple.three_le_card hTrip))
  have hJ := jHull_eq_top_of_isSimpleGroup D.t_mem
  have hO := jOddCore_eq_bot_of_isSimpleGroup D.t_mem
  have hLi : ∀ i, D.L i = ⊤ := fun i => by
    have hn : (D.L i).Normal :=
      Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (hJ ▸ D.le_normalizer i))
    have := HoltData.isSimpleGroup_L (D := D) hO i
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (D.L i) with h' | h'
    · exact absurd h' ((Subgroup.nontrivial_iff_ne_bot _).mp inferInstance)
    · exact h'
  obtain ⟨i₀, hι⟩ := D.exists_forall_eq_of_le_L hO (B := ⊤) top_ne_bot fun i => (hLi i).ge
  let e : G ≃* D.M i₀ := Subgroup.topEquiv.symm.trans
    ((MulEquiv.subgroupCongr (hLi i₀).symm).trans (D.lEquiv hO i₀))
  rcases D.factor i₀ with ⟨hA, h7⟩ | ⟨q, k, hB⟩
  ·
    have hzL : z ∈ D.L i₀ := by rw [hLi i₀]; exact Subgroup.mem_top z
    set c := D.coordEquiv hO hι with hc
    set σ : Equiv.Perm (D.Ψc i₀) := (D.lEquiv hO i₀ ⟨z, hzL⟩ : Equiv.Perm (D.Ψc i₀)) with hσ
    have hσc : ∀ ω, σ (c ω) = c (z • ω) := fun ω =>
      (D.coordEquiv_smul hO hι ⟨z, hzL⟩ ω).symm
    have hfixσ : ∀ ψ, σ ψ = ψ ↔ ψ = c ((1 : G) : G ⧸ componentStab T) := fun ψ => by
      obtain ⟨ω, rfl⟩ := c.surjective ψ
      rw [hσc, c.injective.eq_iff, c.injective.eq_iff]
      exact hTrip.smul_eq_iff ω
    have hσ2 : σ ^ 2 = 1 := by
      have hl : (⟨z, hzL⟩ : D.L i₀) ^ 2 = 1 := Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        exact h.wc.1.2 z hzT)
      rw [hσ, ← Subgroup.coe_pow, ← map_pow, hl, map_one, Subgroup.coe_one]
    have hsign : Equiv.Perm.sign σ = 1 := by
      have hσM : σ ∈ D.M i₀ := (D.lEquiv hO i₀ ⟨z, hzL⟩).2
      have hMA : D.M i₀ = alternatingGroup (D.Ψc i₀) := hA
      rw [hMA] at hσM
      exact Equiv.Perm.mem_alternatingGroup.mp hσM
    have hmod := card_mod_four_of_sign_eq_one hσ2 hfixσ hsign
    have : Nontrivial (D.Ψc i₀) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcardG : Nat.card G = (Fintype.card (D.Ψc i₀)).factorial / 2 := by
      have hMA : D.M i₀ = alternatingGroup (D.Ψc i₀) := hA
      rw [Nat.card_congr e.toEquiv, hMA, nat_card_alternatingGroup, Nat.card_eq_fintype_card]
    have hS10 : Nat.card (S : Subgroup G) = 2 ^ 10 := hL.card_sylow S
    have h10 : 2 ^ 10 ∣ Nat.card G := hS10 ▸ Subgroup.card_subgroup_dvd_card (S : Subgroup G)
    have h11 : ¬ 2 ^ 11 ∣ Nat.card G := fun hd => by
      have hd' := Sylow.pow_dvd_card_of_pow_dvd_card S hd
      rw [hS10] at hd'
      exact absurd (Nat.le_of_dvd (by positivity) hd') (by norm_num)
    exact false_of_factorial hmod h7 hcardG h10 h11
  ·
    let S' : Sylow 2 (D.M i₀) := S.mapSurjective (f := e.toMonoidHom) e.surjective
    have h4 := hB.four_le_card_center_sylow S'
    let eS : (S : Subgroup G) ≃* (S' : Subgroup (D.M i₀)) :=
      (Subgroup.equivMapOfInjective (S : Subgroup G) e.toMonoidHom e.injective).trans
        (MulEquiv.subgroupCongr (Sylow.coe_mapSurjective e.surjective S).symm)
    have hcen : Nat.card (Subgroup.center (S : Subgroup G)) =
        Nat.card (Subgroup.center (S' : Subgroup (D.M i₀))) :=
      Nat.card_congr (Subgroup.centerCongr eS).toEquiv
    have h4' : 4 ≤ Nat.card (Subgroup.center (S : Subgroup G)) := by
      rw [hcen]
      exact h4
    have h2 := A8S.card_center_le_two hZ
    omega

end Steps

theorem centralizer_eq_self {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (_hna : ∃ a b : G, a * b ≠ b * a) (hHolt : CFSG.Holt.H78.HoltTheorem1)
    {T H : Subgroup G} (h : Hyp T H) (hL : LocalFacts T H) :
    Subgroup.centralizer (T : Set G) = T := by
  have hMK := componentStab_le_normalizer_oddCore h hL
  rw [componentStab_eq_top hHolt h hL, top_le_iff, Subgroup.normalizer_eq_top_iff] at hMK
  obtain ⟨S, -, -, z, hzT, hz1, -⟩ := hL.sylow
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (oddCoreOf (Subgroup.centralizer (T : Set G))) with hK | hK
  · rw [hL.centralizer_T_eq, hK, sup_bot_eq]
  · exfalso
    have hzK : z ∈ oddCoreOf (Subgroup.centralizer (T : Set G)) := hK ▸ Subgroup.mem_top z
    exact hz1 (eq_one_of_sq_eq_one_of_odd (h.wc.1.2 z hzT) (FinalC.odd_orderOf_of_mem_oddCoreOf hzK))

end CFSG.CGT.M24S
