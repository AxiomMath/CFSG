module

public import CFSG.LocalAnalysis.ABGTheoremB.V56Inputs
import CFSG.LocalAnalysis.ABGTheoremB.IV1
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.GroupTheory.QuasiDihedralFusion.Defs

public section

namespace CFSG.ABGTheoremB.V56

open CFSG.QuasiDihedralFusion CFSG.ABGLocalTools
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem mul_pow_three_mem_centralizer {T : Subgroup G} {g m : G}
    (hg : g ∈ Subgroup.normalizer (T : Set G)) (hg3 : g ^ 3 ∈ Subgroup.centralizer (T : Set G))
    (hm : m ∈ Subgroup.centralizer (T : Set G)) :
    (m * g) ^ 3 ∈ Subgroup.centralizer (T : Set G) := by
  have e : (m * g) ^ 3 = m * (g * m * g⁻¹) * ((g * g) * m * (g * g)⁻¹) * g ^ 3 := by
    rw [pow_three]
    group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm
    (CFSG.conj_mem_centralizer_of_mem_normalizer hg hm))
    (CFSG.conj_mem_centralizer_of_mem_normalizer (Subgroup.mul_mem _ hg hg) hm)) hg3

private theorem mem_centralizer_of_mem_normalizer_of_mem_sup {O T : Subgroup G}
    (hTO : T ≤ Subgroup.normalizer (O : Set G)) (hbot : ∀ x ∈ T, x ∈ O → x = 1)
    (hTab : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) {m : G}
    (hmN : m ∈ Subgroup.normalizer (T : Set G)) (hmY : m ∈ O ⊔ T) :
    m ∈ Subgroup.centralizer (T : Set G) := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left O T hTO] at hmY
  obtain ⟨a, ha, b, hb, rfl⟩ := hmY
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  have h1 : a * b * t * (a * b)⁻¹ * t⁻¹ ∈ T :=
    T.mul_mem ((Subgroup.mem_normalizer_iff.mp hmN t).mp ht) (T.inv_mem ht)
  have h2 : a * b * t * (a * b)⁻¹ * t⁻¹ ∈ O := by
    have e : a * b * t * (a * b)⁻¹ * t⁻¹ = a * (t * a⁻¹ * t⁻¹) := by
      calc a * b * t * (a * b)⁻¹ * t⁻¹ = a * (b * t) * b⁻¹ * a⁻¹ * t⁻¹ := by group
        _ = a * (t * b) * b⁻¹ * a⁻¹ * t⁻¹ := by rw [hTab b hb t ht]
        _ = a * (t * a⁻¹ * t⁻¹) := by group
    rw [e]
    exact O.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hTO ht) a⁻¹).mp (O.inv_mem ha))
  have h3 := hbot _ h1 h2
  calc t * (a * b) = (a * b * t * (a * b)⁻¹ * t⁻¹)⁻¹ * (a * b) * t := by group
    _ = a * b * t := by rw [h3, inv_one, one_mul]

private theorem three_dvd_automizerIndex_subgroupOf_of_v6 [Finite G] {T H : Subgroup G}
    (hTH : T ≤ H) {g : G} (hgH : g ∈ H) (hg : g ∈ Subgroup.normalizer (T : Set G))
    (h3 : g ^ 3 ∈ Subgroup.centralizer (T : Set G))
    (h1 : g ∉ Subgroup.centralizer (T : Set G)) :
    3 ∣ automizerIndex (T.subgroupOf H) :=
  Semidihedral.AllPrime.qdd_three_dvd_automizerIndex_of (g := ⟨g, hgH⟩) ((qdd_mem_normalizer_subgroupOf_iff hTH).mpr hg)
    ((Semidihedral.AllPrime.qdd_mem_centralizer_subgroupOf_iff hTH).mpr (by simpa using h3))
    (fun h' => h1 ((Semidihedral.AllPrime.qdd_mem_centralizer_subgroupOf_iff hTH).mp h'))

private theorem exists_orderOf_eq_two_mem_centralizer [Finite G] {D X : Subgroup G}
    (hD2 : IsPGroup 2 D) (hDX : D ≤ Subgroup.normalizer (X : Set G))
    (heven : Even (Nat.card X)) :
    ∃ z ∈ X, z ∈ Subgroup.centralizer (D : Set G) ∧ orderOf z = 2 := by
  have hYX : X ⊔ D ≤ Subgroup.normalizer (X : Set G) := sup_le Subgroup.le_normalizer hDX
  obtain ⟨S', hS', hDS'⟩ := exists_isSylowOf_ge_v6 (le_sup_right : D ≤ X ⊔ D) hD2
  have hQ : IsSylowOf 2 (S' ⊓ X) X := hS'.inf_of_le_normalizer le_sup_left hYX
  have hQne : S' ⊓ X ≠ ⊥ := by
    intro hbot
    have h1 := (isSylowOf_iff.mp hQ).2.2
    rw [hbot, Subgroup.relIndex_bot_left] at h1
    exact h1 (even_iff_two_dvd.mp heven)
  have hS'Q : S' ≤ Subgroup.normalizer ((S' ⊓ X : Subgroup G) : Set G) := fun g hg =>
    mem_normalizer_inf_of_mem (Subgroup.le_normalizer hg) (hYX (hS'.le hg))
  have hW := inf_centerOf_ne_bot_of_isPGroup hS'.isPGroup inf_le_left hS'Q hQne
  have hW2 : IsPGroup 2 (S' ⊓ X ⊓ centerOf S' : Subgroup G) :=
    hS'.isPGroup.to_le (inf_le_left.trans inf_le_left)
  have h2 : 2 ∣ Nat.card (S' ⊓ X ⊓ centerOf S' : Subgroup G) :=
    hW2.card_eq_or_dvd.resolve_left (fun h => hW (Subgroup.card_eq_one.mp h))
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hwm := w.2
  rw [Subgroup.mem_inf, Subgroup.mem_inf] at hwm
  obtain ⟨⟨-, hwX⟩, hwZ⟩ := hwm
  refine ⟨w, hwX, ?_, by rw [Subgroup.orderOf_coe]; exact hw⟩
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  exact (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hwZ).2) d (hDS' hd)

theorem three_dvd_automizerIndex_of_subset_mul [Finite G] {K M O H T : Subgroup G}
    (hOK : O ≤ K) (hKO : K ≤ Subgroup.normalizer (O : Set G)) (hO : Odd (Nat.card O))
    (hcov : (K : Set G) ⊆ (O : Set G) * (M : Set G)) (hMK : M ≤ K) (hMH : M ≤ H)
    (hTM : T ≤ M) (hT2 : IsPGroup 2 T) (hTab : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (h3 : 3 ∣ automizerIndex (T.subgroupOf K)) : 3 ∣ automizerIndex (T.subgroupOf H) := by
  have hTK : T ≤ K := hTM.trans hMK
  have hTO : T ≤ Subgroup.normalizer (O : Set G) := hTK.trans hKO
  have hbot : ∀ x ∈ T, x ∈ O → x = 1 := fun x hxT hxO =>
    CFSG.eq_one_of_mem_of_mem_odd hT2 hO hxT hxO
  have hKOM : (K : Set G) = (O : Set G) * (M : Set G) :=
    hcov.antisymm (Set.mul_subset_iff.mpr fun a ha b hb => K.mul_mem (hOK ha) (hMK hb))
  obtain ⟨g, hgK, hgN, hg3, hg1⟩ := exists_of_three_dvd_automizerIndex_subgroupOf hTK h3
  have hgOM : g ∈ (O : Set G) * (M : Set G) := by
    rw [← hKOM]
    exact hgK
  obtain ⟨o, ho, u, hu, rfl⟩ := hgOM
  have hTA : T ≤ Subgroup.normalizer ((M ⊓ O : Subgroup G) : Set G) := fun t ht =>
    mem_normalizer_inf_of_mem (Subgroup.le_normalizer (hTM ht)) (hTO ht)
  have hTsyl : IsSylowOf 2 T (M ⊓ O ⊔ T) := by
    refine isSylowOf_iff.mpr ⟨le_sup_right, hT2, ?_⟩
    rw [relIndex_sup_eq_relIndex_of_le_normalizer hTA]
    intro h2
    exact (hO.of_dvd_nat (Subgroup.card_dvd_of_le inf_le_right)).not_two_dvd_nat
      (h2.trans (Dvd.intro _ (Subgroup.relIndex_mul_card T (M ⊓ O))))
  have hmemP' : ∀ t : G, u * t * u⁻¹ ∈ T.map (MulAut.conj u).toMonoidHom ↔ t ∈ T := fun t =>
    Subgroup.mem_map_iff_mem (f := (MulAut.conj u).toMonoidHom) (MulAut.conj u).injective
  have hP'X : T.map (MulAut.conj u).toMonoidHom ≤ M ⊓ O ⊔ T := by
    rintro _ ⟨t, ht, rfl⟩
    change u * t * u⁻¹ ∈ M ⊓ O ⊔ T
    have ht' : o * u * t * (o * u)⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.mp hgN t).mp ht
    have ha : u * t * u⁻¹ * (o * u * t * (o * u)⁻¹)⁻¹ ∈ M ⊓ O := by
      refine Subgroup.mem_inf.mpr ⟨M.mul_mem (M.mul_mem (M.mul_mem hu (hTM ht)) (M.inv_mem hu))
        (M.inv_mem (hTM ht')), ?_⟩
      have e : u * t * u⁻¹ * (o * u * t * (o * u)⁻¹)⁻¹ =
          o⁻¹ * ((o * u * t * (o * u)⁻¹) * o * (o * u * t * (o * u)⁻¹)⁻¹) := by group
      rw [e]
      exact O.mul_mem (O.inv_mem ho) ((Subgroup.mem_normalizer_iff.mp (hTO ht') o).mp ho)
    have e : u * t * u⁻¹ =
        (u * t * u⁻¹ * (o * u * t * (o * u)⁻¹)⁻¹) * (o * u * t * (o * u)⁻¹) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right ht')
  have hP'syl : IsSylowOf 2 (T.map (MulAut.conj u).toMonoidHom) (M ⊓ O ⊔ T) := by
    refine isSylowOf_of_card hP'X ?_
    rw [Subgroup.card_map_of_injective (MulAut.conj u).injective]
    exact hTsyl.card_eq
  obtain ⟨k, hkX, hk⟩ := exists_mem_conj_of_isSylowOf hTsyl hP'syl
  have hkM : k ∈ M := (sup_le inf_le_left hTM : M ⊓ O ⊔ T ≤ M) hkX
  have hkOT : k ∈ O ⊔ T := (sup_le_sup_right inf_le_right T : M ⊓ O ⊔ T ≤ O ⊔ T) hkX
  have hnN : k⁻¹ * u ∈ Subgroup.normalizer (T : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro t
    have e : k⁻¹ * u * t * (k⁻¹ * u)⁻¹ = k⁻¹ * (u * t * u⁻¹) * k := by group
    rw [e, ← hk, hmemP']
  have hm : k⁻¹ * u * (o * u)⁻¹ ∈ Subgroup.centralizer (T : Set G) := by
    refine mem_centralizer_of_mem_normalizer_of_mem_sup hTO hbot hTab
      ((Subgroup.normalizer _).mul_mem hnN ((Subgroup.normalizer _).inv_mem hgN)) ?_
    have e : k⁻¹ * u * (o * u)⁻¹ = k⁻¹ * o⁻¹ := by group
    rw [e]
    exact (O ⊔ T).mul_mem ((O ⊔ T).inv_mem hkOT) (Subgroup.mem_sup_left (O.inv_mem ho))
  have hn : k⁻¹ * u = (k⁻¹ * u * (o * u)⁻¹) * (o * u) := by group
  refine three_dvd_automizerIndex_subgroupOf_of_v6 (hTM.trans hMH)
    (hMH (M.mul_mem (M.inv_mem hkM) hu)) hnN ?_ ?_
  · rw [hn]
    exact mul_pow_three_mem_centralizer hgN hg3 hm
  · intro hnC
    rw [hn] at hnC
    exact hg1 ((Subgroup.mul_mem_cancel_left _ hm).mp hnC)

theorem exists_ne_one_mem_T_of_even [Finite G] {σ : Setting G} (hσ : σ.IsValid)
    (hC : CStructure σ) {X : Subgroup G} (hDX : σ.D ≤ Subgroup.normalizer (X : Set G))
    (heven : Even (Nat.card X)) : ∃ t ∈ σ.T, t ≠ 1 ∧ t ∈ X := by
  have hD2 : IsPGroup 2 σ.D := σ.S.isPGroup.to_le σ.D_le_S
  obtain ⟨z, hzX, hzD, hzord⟩ := exists_orderOf_eq_two_mem_centralizer hD2 hDX heven
  have hzC : z ∈ σ.C := Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (σ.T_le_D hσ)) hzD
  have hCeq := hC.C_eq
  have homega := hC.omega
  generalize hF : σ.D ⊓ Subgroup.centralizer (σ.T : Set G) = F₀ at hCeq homega
  have hF₀D : F₀ ≤ σ.D := by rw [← hF]; exact inf_le_left
  have hF₀C : F₀ ≤ σ.C := by rw [← hF]; exact inf_le_right
  have hF₀2 : IsPGroup 2 F₀ := hD2.to_le hF₀D
  have hF₀syl : IsSylowOf 2 F₀ σ.C := by
    refine isSylowOf_iff.mpr ⟨hF₀C, hF₀2, ?_⟩
    have h1 := relIndex_sup_eq_relIndex_of_le_normalizer
      (hF₀C.trans (le_normalizer_oddCoreIn σ.C))
    rw [hCeq] at h1
    rw [h1]
    intro h2
    exact (odd_card_oddCoreIn σ.C).not_two_dvd_nat
      (h2.trans (Dvd.intro _ (Subgroup.relIndex_mul_card F₀ (oddCoreIn σ.C))))
  have hzF₀ : z ∈ F₀ := by
    have hzc : z ∈ Subgroup.centralizer (F₀ : Set G) :=
      Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hF₀D) hzD
    have hzN : Subgroup.zpowers z ≤ Subgroup.normalizer (F₀ : Set G) :=
      Subgroup.zpowers_le.mpr (Subgroup.centralizer_le_normalizer _ hzc)
    have hz2 : IsPGroup 2 (Subgroup.zpowers z) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hzord, pow_one])
    have hle : F₀ ⊔ Subgroup.zpowers z ≤ σ.C := sup_le hF₀C (Subgroup.zpowers_le.mpr hzC)
    have heq := hF₀syl.eq_of_le le_sup_left hle (hF₀2.to_sup_of_normal_left' hz2 hzN)
    rw [← heq]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  refine ⟨z, homega z hzF₀ ?_, ?_, hzX⟩
  · rw [← hzord]
    exact pow_orderOf_eq_one z
  · rintro rfl
    rw [orderOf_one] at hzord
    exact absurd hzord (by norm_num)

end CFSG.ABGTheoremB.V56
