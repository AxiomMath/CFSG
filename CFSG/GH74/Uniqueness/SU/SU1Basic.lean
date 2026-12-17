module

import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.GroupTheory.ElemAbelianClosure
public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.LocalAnalysis.SectionRank.PRank
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.GH74.Uniqueness.SU.SU1

open Subgroup

variable {G : Type*} [Group G]

section Finite

variable [Finite G] {p : ℕ}

theorem le_pRank (hp : 1 < p) {H E : Subgroup G} (hEH : E ≤ H) (hE : Open.IsElemAbelian p E)
    {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ Open.pRank p H := CFSG.SectionRank.le_pRank hp hEH hE hk

theorem pRank_le_of {H : Subgroup G} {m : ℕ}
    (h : ∀ E : Subgroup G, E ≤ H → Open.IsElemAbelian p E → ∀ k, Nat.card E = p ^ k → k ≤ m) :
    Open.pRank p H ≤ m := by
  unfold Open.pRank
  refine csSup_le (rank_set_nonempty p H) ?_
  rintro k ⟨E, hEH, hE, hk⟩
  exact h E hEH hE k hk

omit [Finite G] in
theorem exists_subgroup_card (hp : p.Prime) {E : Subgroup G} (hE : Open.IsElemAbelian p E)
    {j k : ℕ} (hjk : j ≤ k) (hk : Nat.card E = p ^ k) :
    ∃ F : Subgroup G, F ≤ E ∧ Open.IsElemAbelian p F ∧ Nat.card F = p ^ j := by
  have := Fact.mk hp
  have hP : IsPGroup p E := fun g => ⟨1, by
    have h := (EvenSporadicStandard.Solomon78.wsup_isElemAbelian_iff.mp hE).2 g.1 g.2
    apply Subtype.ext
    simpa using h⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card hp hP
    (n := j) (by rw [hk]; exact Nat.pow_le_pow_right hp.pos hjk)
  refine ⟨H.map E.subtype, Subgroup.map_subtype_le H, ?_, ?_⟩
  · exact RankThree.PartTwo.Late.item1923Two_isElemAbelian_mono (Subgroup.map_subtype_le H) hE
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hH]

theorem exists_isElemAbelian_of_le_pRank (hp : p.Prime) {H : Subgroup G} {k : ℕ}
    (hk : k ≤ Open.pRank p H) :
    ∃ E : Subgroup G, E ≤ H ∧ Open.IsElemAbelian p E ∧ Nat.card E = p ^ k := by
  obtain ⟨E, hEH, hE, hcard⟩ := exists_pRank hp.one_lt H
  obtain ⟨F, hFE, hF, hFcard⟩ := exists_subgroup_card hp hE hk hcard
  exact ⟨F, hFE.trans hEH, hF, hFcard⟩

end Finite

section PGroup

variable [Finite G] {p : ℕ}

theorem exists_central_of_normal (hp : p.Prime) {P U : Subgroup G} (hP : IsPGroup p P)
    (hUP : U ≤ P) (hnorm : ∀ g ∈ P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) (hne : U ≠ ⊥) :
    ∃ z ∈ U, z ≠ 1 ∧ ∀ g ∈ P, g * z = z * g := by
  have := Fact.mk hp
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hN : (U.subgroupOf P).Normal :=
    (Subgroup.normal_subgroupOf_iff hUP).mpr (fun h k hh hk => hnorm k hk h hh)
  have hne' : U.subgroupOf P ≠ ⊥ := by
    intro h
    rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hUP] at h
    exact hne h
  have h2 := Group.IsNilpotent.inf_center_ne_bot_of_normal (H := U.subgroupOf P) hne'
  obtain ⟨⟨a, ha⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h2
  obtain ⟨haU, haC⟩ := Subgroup.mem_inf.mp ha
  refine ⟨(a : G), haU, ?_, fun g hg => ?_⟩
  · intro h
    apply ha1
    apply Subtype.ext
    apply Subtype.ext
    simpa using h
  · have := Subgroup.mem_center_iff.mp haC ⟨g, hg⟩
    exact congrArg Subtype.val this

theorem relIndex_centralizer_le (hp : p.Prime) {P U : Subgroup G} (hP : IsPGroup p P)
    (hnorm : ∀ g ∈ P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) (hcard : Nat.card U ≤ p ^ 2) {x : G}
    (hxU : x ∈ U) (hx1 : x ≠ 1) : (centralizer ({x} : Set G)).relIndex P ≤ p := by
  have := Fact.mk hp
  let _ : MulAction P G :=
    MulAction.compHom G ((ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom.comp P.subtype)
  have hsmul : ∀ (g : P) (y : G), g • y = (g : G) * y * (g : G)⁻¹ := fun g y =>
    ConjAct.smul_def (g : G) y
  have hstab : MulAction.stabilizer P x = (centralizer ({x} : Set G)).subgroupOf P := by
    ext g
    rw [MulAction.mem_stabilizer_iff, hsmul, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      have := congrArg (fun t => t * (g : G)) h
      rw [commute_iff_eq]
      simpa [mul_assoc] using this
    · intro h
      rw [h]
      simp
  have hindex : (centralizer ({x} : Set G)).relIndex P = (MulAction.orbit P x).ncard := by
    rw [Subgroup.relIndex, ← hstab, MulAction.index_stabilizer]
  have horbit : MulAction.orbit P x ⊆ (U : Set G) \ {1} := by
    rintro _ ⟨g, rfl⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hsmul]
      exact hnorm g g.2 x hxU
    · intro h
      rw [Set.mem_singleton_iff, hsmul] at h
      apply hx1
      have := congrArg (fun t => (g : G)⁻¹ * t * (g : G)) h
      simpa [mul_assoc] using this
  have hfin : ((U : Set G) \ {1}).Finite := Set.toFinite _
  have hUcard : (U : Set G).ncard = Nat.card U := (Nat.card_coe_set_eq (U : Set G)).symm
  have hle : (MulAction.orbit P x).ncard ≤ p ^ 2 - 1 := by
    refine (Set.ncard_le_ncard horbit hfin).trans ?_
    rw [Set.ncard_sdiff_singleton_of_mem (by exact U.one_mem), hUcard]
    omega
  obtain ⟨n, hn⟩ := hP.index ((centralizer ({x} : Set G)).subgroupOf P)
  have hn' : (MulAction.orbit P x).ncard = p ^ n := by
    rw [← hindex]
    exact hn
  have hlt : p ^ n < p ^ 2 := by
    have : p ^ 2 - 1 < p ^ 2 := Nat.sub_lt (pow_pos hp.pos 2) one_pos
    omega
  have hn2 : n < 2 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  calc (centralizer ({x} : Set G)).relIndex P = p ^ n := hn
    _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
    _ = p := pow_one p

end PGroup

section Vertices

variable [Finite G] {p : ℕ}

omit [Finite G] in
theorem pow_eq_self_of_le (hp : p.Prime) {n : ℕ} (hle : p ^ n ≤ p) (hne : p ^ n ≠ 1) :
    p ^ n = p := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd (by rw [h0, pow_zero]) hne
    · have : n = 1 := by omega
      rw [this, pow_one]
  · have h1 : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos h2
    have h3 : p < p ^ 2 := by
      have := hp.one_lt
      nlinarith
    omega

theorem isElemAbelian_card_sup_zpowers (hp : p.Prime) {a y : G} (ha : a ^ p = 1) (hy : y ^ p = 1)
    (ha1 : a ≠ 1) (hya : y ∉ zpowers a) (hcomm : a * y = y * a) :
    Open.IsElemAbelian p (zpowers a ⊔ zpowers y) ∧
      Nat.card (zpowers a ⊔ zpowers y : Subgroup G) = p ^ 2 := by
  have := Fact.mk hp
  have hcomm' : ∀ s ∈ zpowers a, ∀ t ∈ zpowers y, s * t = t * s := by
    rintro s ⟨m, rfl⟩ t ⟨n, rfl⟩
    exact ((Commute.zpow_zpow (show Commute a y from hcomm) m n)).eq
  have hel : Open.IsElemAbelian p (zpowers a ⊔ zpowers y) :=
    Open.IsElemAbelian.sup_of_commute (Quasithin.isElemAbelian_zpowers_of_pow_eq_one ha) (Quasithin.isElemAbelian_zpowers_of_pow_eq_one hy) hcomm'
  refine ⟨hel, ?_⟩
  have hy1 : y ≠ 1 := fun h => hya (h ▸ one_mem _)
  have hoa : orderOf a = p := orderOf_eq_prime ha ha1
  have hoy : orderOf y = p := orderOf_eq_prime hy hy1
  have hup : Nat.card (zpowers a ⊔ zpowers y : Subgroup G) ≤ p ^ 2 := by
    refine (natCard_sup_le_mul_of_commute hcomm').trans ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hoa, hoy, sq]
  have hlt : zpowers a < zpowers a ⊔ zpowers y :=
    lt_of_le_of_ne le_sup_left (fun h => hya (h ▸ Subgroup.mem_sup_right (mem_zpowers y)))
  have hcl := SignalizerFunctor.Helpers.subgroup_card_strict_mono hlt
  rw [Nat.card_zpowers, hoa] at hcl
  obtain ⟨k, hk⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hel
  rw [hk] at hcl hup ⊢
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have : k ≤ 1 := by omega
    have : p ^ k ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos this
    rw [pow_one] at this
    omega
  exact le_antisymm hup (Nat.pow_le_pow_right hp.pos hk2)

theorem exists_vertex_le (hp : p.Prime) {F : Subgroup G} (hF : Open.IsElemAbelian p F)
    (hcard : p ^ 2 ≤ Nat.card F) :
    ∃ W : Subgroup G, W ≤ F ∧ Open.IsElemAbelian p W ∧ Nat.card W = p ^ 2 := by
  obtain ⟨k, hk⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hF
  have hk2 : 2 ≤ k := by
    rw [hk] at hcard
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard
  exact exists_subgroup_card hp hF hk2 hk

theorem exists_other_vertex (hp : p.Prime) {U F : Subgroup G} (hU : Nat.card U = p ^ 2)
    (hF : Open.IsElemAbelian p F) (hcard : p ^ 3 ≤ Nat.card F) :
    ∃ W : Subgroup G, W ≤ F ∧ Open.IsElemAbelian p W ∧ Nat.card W = p ^ 2 ∧ W ≠ U := by
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
  obtain ⟨W₀, hW₀F, hW₀, hW₀card⟩ := exists_vertex_le hp hF (hp3.trans hcard)
  by_cases hWU : W₀ = U
  swap
  · exact ⟨W₀, hW₀F, hW₀, hW₀card, hWU⟩
  subst hWU
  have hexy : ∃ y ∈ F, y ∉ W₀ := by
    by_contra hcon
    have hle : F ≤ W₀ := fun y hy => by_contra (fun hy' => hcon ⟨y, hy, hy'⟩)
    have := Subgroup.card_le_of_le hle
    have h3 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by norm_num)
    omega
  obtain ⟨y, hyF, hyW⟩ := hexy
  have hbot : W₀ ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hW₀card
    have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
    omega
  obtain ⟨⟨a, haW⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  have ha1' : a ≠ 1 := fun h => ha1 (Subtype.ext h)
  have haF : a ∈ F := hW₀F haW
  have hF' := EvenSporadicStandard.Solomon78.wsup_isElemAbelian_iff.mp hF
  have hyz : y ∉ zpowers a := fun h => hyW (Subgroup.zpowers_le.mpr haW h)
  obtain ⟨hel, hcardW⟩ := isElemAbelian_card_sup_zpowers hp (hF'.2 a haF) (hF'.2 y hyF) ha1' hyz
    (hF'.1 a haF y hyF)
  refine ⟨zpowers a ⊔ zpowers y, sup_le (Subgroup.zpowers_le.mpr haF)
    (Subgroup.zpowers_le.mpr hyF), hel, hcardW, ?_⟩
  intro h
  exact hyW (h ▸ Subgroup.mem_sup_right (mem_zpowers y))

theorem sup_isElemAbelian_card (hp : p.Prime) {A B : Subgroup G} (hA : Open.IsElemAbelian p A)
    (hAcard : Nat.card A = p ^ 2) (hB : Open.IsElemAbelian p B) (hBcard : Nat.card B = p ^ 2)
    (hne : A ≠ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Open.IsElemAbelian p (A ⊔ B) ∧ p ^ 3 ≤ Nat.card (A ⊔ B : Subgroup G) := by
  have hel := Open.IsElemAbelian.sup_of_commute hA hB hAB
  refine ⟨hel, ?_⟩
  have hlt : A < A ⊔ B := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have hBA : B ≤ A := h ▸ le_sup_right
    exact (Subgroup.eq_of_le_of_card_ge hBA (by rw [hAcard, hBcard])).symm
  have hcl := SignalizerFunctor.Helpers.subgroup_card_strict_mono hlt
  obtain ⟨k, hk⟩ := LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hel
  rw [hAcard, hk] at hcl
  have hk3 : 3 ≤ k := by
    by_contra hcon
    have : k ≤ 2 := by omega
    have : p ^ k ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos this
    omega
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos hk3

end Vertices

end CFSG.GH74.Uniqueness.SU.SU1
