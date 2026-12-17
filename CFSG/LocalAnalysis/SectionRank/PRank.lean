module

public import CFSG.Open.Defs

public section

namespace CFSG.SectionRank

open CFSG.Open

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem pRank_bddAbove (hp : 1 < p) (H : Subgroup G) :
    BddAbove {k | ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ k} := by
  refine ⟨Nat.card G, ?_⟩
  rintro k ⟨E, -, -, hk⟩
  have h1 : k < p ^ k := Nat.lt_pow_self hp
  have h2 : Nat.card E ≤ Nat.card G := Subgroup.card_le_card_group E
  change k ≤ Nat.card G
  omega

theorem le_pRank (hp : 1 < p) {H E : Subgroup G} (hEH : E ≤ H) (hE : IsElemAbelian p E)
    {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ pRank p H :=
  le_csSup (pRank_bddAbove hp H) ⟨E, hEH, hE, hk⟩

theorem exists_pRank (hp : 1 < p) (H : Subgroup G) :
    ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ pRank p H :=
  Nat.sSup_mem (s := {k | ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ k})
    ⟨0, ⊥, bot_le, LocalAnalysis.UniquenessCase.PartOne.Section8.isElemAbelian_bot_aux p, by simp⟩ (pRank_bddAbove hp H)

theorem pRank_le (hp : 1 < p) {H : Subgroup G} {k : ℕ}
    (h : ∀ E : Subgroup G, E ≤ H → IsElemAbelian p E → Nat.card E ≤ p ^ k) :
    pRank p H ≤ k := by
  obtain ⟨E, hEH, hE, hcard⟩ := exists_pRank hp H
  have := h E hEH hE
  rw [hcard] at this
  exact (Nat.pow_le_pow_iff_right hp).1 this

theorem pRank_mono (hp : 1 < p) {H K : Subgroup G} (hHK : H ≤ K) : pRank p H ≤ pRank p K := by
  obtain ⟨E, hEH, hE, hcard⟩ := exists_pRank hp H
  exact le_pRank hp (hEH.trans hHK) hE hcard

omit [Finite G] in
theorem isElemAbelian_map {G' : Type*} [Group G'] {E : Subgroup G} (hE : IsElemAbelian p E)
    (f : G →* G') : IsElemAbelian p (E.map f) := by
  have := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx, hax⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨z, hz, hbz⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    change (a : G') * b = b * a
    rw [← hax, ← hbz, ← map_mul, ← map_mul]
    exact congrArg (fun w : E => f w) (mul_comm' (⟨x, hx⟩ : E) ⟨z, hz⟩)
  · obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
    rw [← map_pow, hE.2 x hx, map_one]

theorem le_pRank_of_injective {A : Type*} [Group A] (hp : 1 < p)
    (hcomm : ∀ a b : A, a * b = b * a) (hpow : ∀ a : A, a ^ p = 1) {k : ℕ}
    (hA : Nat.card A = p ^ k) (f : A →* G) (hf : Function.Injective f) {H : Subgroup G}
    (hH : f.range ≤ H) : k ≤ pRank p H := by
  refine le_pRank hp hH ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩ ?_
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 a.2
    obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 b.2
    apply Subtype.ext
    change (a : G) * b = b * a
    rw [← hx, ← hz, ← map_mul, ← map_mul, hcomm]
  · obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hy
    rw [← map_pow, hpow, map_one]
  · rw [← hA]
    exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

variable {G' : Type*} [Group G'] [Finite G']

theorem pRank_le_map (hp : 1 < p) (f : G →* G') (hf : Function.Injective f) (H : Subgroup G) :
    pRank p H ≤ pRank p (H.map f) := by
  obtain ⟨E, hEH, hE, hcard⟩ := exists_pRank hp H
  refine le_pRank hp (Subgroup.map_mono hEH) (isElemAbelian_map hE f) ?_
  rw [Subgroup.card_map_of_injective hf, hcard]

theorem pRank_top_le_of_injective (hp : 1 < p) (f : G →* G') (hf : Function.Injective f) :
    pRank p (⊤ : Subgroup G) ≤ pRank p (⊤ : Subgroup G') :=
  (pRank_le_map hp f hf ⊤).trans (pRank_mono hp le_top)

theorem pRank_top_eq_of_mulEquiv (hp : 1 < p) (e : G ≃* G') :
    pRank p (⊤ : Subgroup G) = pRank p (⊤ : Subgroup G') :=
  le_antisymm (pRank_top_le_of_injective hp e.toMonoidHom e.injective)
    (pRank_top_le_of_injective hp e.symm.toMonoidHom e.symm.injective)

omit [Finite G'] in
theorem comm_pow_of_injective {A : Type*} [Group A] {f : A →* G'} (hf : Function.Injective f)
    (hcomm : ∀ a b : A, f a * f b = f b * f a) (hpow : ∀ a : A, f a ^ p = 1) :
    (∀ a b : A, a * b = b * a) ∧ ∀ a : A, a ^ p = 1 :=
  ⟨fun a b => hf (by rw [map_mul, map_mul, hcomm]),
    fun a => hf (by rw [map_pow, hpow, map_one])⟩

theorem pRank_quotient_eq [hp : Fact p.Prime] (N : Subgroup G) [N.Normal]
    (hN : ¬ p ∣ Nat.card N) :
    pRank p (⊤ : Subgroup (G ⧸ N)) = pRank p (⊤ : Subgroup G) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hcop : ∀ {k : ℕ}, Nat.Coprime (p ^ k) (Nat.card N) := fun {k} =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hN)
  apply le_antisymm
  ·
    obtain ⟨E, -, hE, hcard⟩ := exists_pRank hp1 (⊤ : Subgroup (G ⧸ N))
    set P : Subgroup G := E.comap (QuotientGroup.mk' N)
    have hPcard : Nat.card P = Nat.card N * p ^ pRank p (⊤ : Subgroup (G ⧸ N)) := by
      rw [← hcard]
      exact QuotientGroup.card_preimage_mk N (E : Set (G ⧸ N))
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p P))
    have hScard : Nat.card S = p ^ pRank p (⊤ : Subgroup (G ⧸ N)) := by
      rw [Sylow.card_eq_multiplicity, hPcard, Nat.factorization_mul (Nat.card_pos.ne')
        (pow_ne_zero _ hp.out.ne_zero), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hN, Nat.Prime.factorization_pow hp.out,
        Finsupp.single_eq_same, zero_add]
    set ι : S →* G := P.subtype.comp (S : Subgroup P).subtype
    set φ : S →* E := ((QuotientGroup.mk' N).comp ι).codRestrict E fun s => s.1.2
    have hker : ∀ s : S, ι s ∈ N → s = 1 := by
      intro s hs
      have hdisj := Subgroup.disjoint_of_coprime_natCard (H := (S : Subgroup P).map P.subtype)
        (K := N) (by
          rw [Subgroup.card_map_of_injective Subtype.val_injective, hScard]
          exact hcop)
      have h1 : ι s ∈ (S : Subgroup P).map P.subtype ⊓ N :=
        ⟨⟨s, s.2, rfl⟩, hs⟩
      rw [hdisj.eq_bot, Subgroup.mem_bot] at h1
      exact Subtype.ext (Subtype.ext h1)
    have hφ : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro s hs
      rw [MonoidHom.mem_ker] at hs
      have h2 : (QuotientGroup.mk' N) (ι s) = 1 := congrArg Subtype.val hs
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
      exact (Subgroup.mem_bot).2 (hker s h2)
    have := hE.1
    obtain ⟨hcomm, hpow⟩ := comm_pow_of_injective (p := p) hφ (fun a b => mul_comm' _ _)
      (fun a => Subtype.ext (by
        rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
        exact hE.2 _ (φ a).2))
    refine le_pRank_of_injective hp1 hcomm hpow hScard ι ?_ le_top
    exact Subtype.val_injective.comp Subtype.val_injective
  ·
    obtain ⟨E, -, hE, hcard⟩ := exists_pRank hp1 (⊤ : Subgroup G)
    have hdisj : Disjoint E N := Subgroup.disjoint_of_coprime_natCard (by rw [hcard]; exact hcop)
    have hinj : Function.Injective ((QuotientGroup.mk' N).comp E.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro s hs
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at hs
      have h1 : (s : G) ∈ E ⊓ N := ⟨s.2, hs⟩
      rw [hdisj.eq_bot, Subgroup.mem_bot] at h1
      exact (Subgroup.mem_bot).2 (Subtype.ext h1)
    have := hE.1
    exact le_pRank_of_injective hp1 (fun a b => mul_comm' a b)
      (fun a => Subtype.ext (by
        rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
        exact hE.2 _ a.2)) hcard _ hinj le_top

end CFSG.SectionRank

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

public theorem add_le_pRank_local {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    {E₁ E₂ H : Subgroup G} (hE₁ : CFSG.Open.IsElemAbelian p E₁)
    (hE₂ : CFSG.Open.IsElemAbelian p E₂) {r₁ r₂ : ℕ} (h₁ : Nat.card E₁ = p ^ r₁)
    (h₂ : Nat.card E₂ = p ^ r₂) (hc : ∀ x ∈ E₁, ∀ y ∈ E₂, Commute x y) (hdisj : E₁ ⊓ E₂ = ⊥)
    (h₁H : E₁ ≤ H) (h₂H : E₂ ≤ H) : r₁ + r₂ ≤ CFSG.Open.pRank p H := by
  let f : E₁ × E₂ →* G := MonoidHom.noncommCoprod E₁.subtype E₂.subtype
    (fun x y => hc x x.2 y y.2)
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    have h : (x : G) * y = 1 := hxy
    have hx : (x : G) ∈ E₁ ⊓ E₂ := Subgroup.mem_inf.2 ⟨x.2, by
      rw [eq_inv_of_mul_eq_one_left h]
      exact E₂.inv_mem y.2⟩
    rw [hdisj, Subgroup.mem_bot] at hx
    have hy : (y : G) = 1 := by rw [hx, one_mul] at h; exact h
    rw [Subgroup.mem_bot, Prod.mk_eq_one]
    exact ⟨Subtype.ext hx, Subtype.ext hy⟩
  have hc₁ := hE₁.1
  have hc₂ := hE₂.1
  refine CFSG.SectionRank.le_pRank_of_injective hp.one_lt (A := E₁ × E₂) ?_ ?_ ?_ f hf ?_
  · rintro ⟨a, b⟩ ⟨c, d⟩
    exact Prod.ext (mul_comm' a c) (mul_comm' b d)
  · rintro ⟨a, b⟩
    exact Prod.ext (Subtype.ext (hE₁.2 a a.2)) (Subtype.ext (hE₂.2 b b.2))
  · rw [Nat.card_prod, h₁, h₂, pow_add]
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact H.mul_mem (h₁H a.2) (h₂H b.2)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.l62sit_pRank_map_subtype (hp : 1 < p) (K : Subgroup G) (H : Subgroup K) :
    CFSG.Open.pRank p (H.map K.subtype) = CFSG.Open.pRank p H := by
  apply le_antisymm
  · obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank hp (H.map K.subtype)
    have hEK : E ≤ K := hEH.trans (Subgroup.map_subtype_le H)
    refine CFSG.SectionRank.le_pRank hp (E := E.subgroupOf K) ?_ ?_ ?_
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hEH hx
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hy
    · have hc := hE.1
      refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
      · have := congrArg Subtype.val
          (mul_comm' (⟨((a : K) : G), a.2⟩ : E) ⟨((b : K) : G), b.2⟩)
        apply Subtype.ext
        apply Subtype.ext
        simpa using this
      · apply Subtype.ext
        simpa using hE.2 _ hx
    · rw [← hcard]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEK).toEquiv
  · exact CFSG.SectionRank.pRank_le_map hp K.subtype K.subtype_injective H

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG.LocalAnalysis.UniquenessCase.UC6
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem uc611_one_le_pRank_zpowers {y : G} (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1) :
    1 ≤ CFSG.Open.pRank 3 (zpowers y) := by
  have hel : IsElemAbelian 3 (zpowers y) := by
    refine ⟨inferInstance, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy3, one_zpow]
  exact CFSG.SectionRank.le_pRank Nat.prime_three.one_lt le_rfl hel (k := 1) (by
    rw [Nat.card_zpowers, orderOf_eq_prime hy3 hy1, pow_one])

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem k89ooy_ne_bot_of_one_le_pRank {G : Type} [Group G] [Finite G] {Q : Subgroup G}
    (h : 1 ≤ CFSG.Open.pRank 3 Q) : Q ≠ ⊥ := by
  intro hbot
  have hzero : CFSG.Open.pRank 3 Q ≤ 0 := by
    rw [hbot]
    refine CFSG.SectionRank.pRank_le (p := 3) (by norm_num) ?_
    intro E hE _
    have hEb : E = ⊥ := eq_bot_iff.mpr hE
    rw [hEb, Subgroup.card_bot]
    norm_num
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.Quasithin
open CFSG.Open
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.pRank_add_le_pRank_sup' {p : ℕ} (hp : p.Prime) {A B : Subgroup X}
    (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) (hAB : A ⊓ B = ⊥) :
    CFSG.Open.pRank p A + CFSG.Open.pRank p B ≤ CFSG.Open.pRank p (A ⊔ B) := by
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨E₁, hE₁A, hE₁, hc₁⟩ := CFSG.SectionRank.exists_pRank hp1 A
  obtain ⟨E₂, hE₂B, hE₂, hc₂⟩ := CFSG.SectionRank.exists_pRank hp1 B
  let f : E₁ × E₂ →* X := MonoidHom.noncommCoprod E₁.subtype E₂.subtype
    (fun x y => hc x (hE₁A x.2) y (hE₂B y.2))
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    have h : (x : X) * y = 1 := hxy
    have hx : (x : X) ∈ A ⊓ B := Subgroup.mem_inf.2 ⟨hE₁A x.2, by
      rw [eq_inv_of_mul_eq_one_left h]
      exact B.inv_mem (hE₂B y.2)⟩
    rw [hAB, Subgroup.mem_bot] at hx
    have hy : (y : X) = 1 := by rw [hx, one_mul] at h; exact h
    rw [Subgroup.mem_bot, Prod.mk_eq_one]
    exact ⟨Subtype.ext hx, Subtype.ext hy⟩
  have hc₁' := hE₁.1
  have hc₂' := hE₂.1
  refine CFSG.SectionRank.le_pRank_of_injective hp1 (A := E₁ × E₂) ?_ ?_ ?_ f hf ?_
  · rintro ⟨a, b⟩ ⟨c, d⟩
    exact Prod.ext (mul_comm' a c) (mul_comm' b d)
  · rintro ⟨a, b⟩
    exact Prod.ext (Subtype.ext (hE₁.2 a a.2)) (Subtype.ext (hE₂.2 b b.2))
  · rw [Nat.card_prod, hc₁, hc₂, pow_add]
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact (A ⊔ B).mul_mem (Subgroup.mem_sup_left (hE₁A a.2)) (Subgroup.mem_sup_right (hE₂B b.2))

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.R8107Odd
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_three_dvd_card_of_pRank_eq_one {L : Subgroup G} (h : CFSG.Open.pRank 3 L = 1) :
    3 ∣ Nat.card L := by
  obtain ⟨E, hEL, -, hE⟩ := CFSG.SectionRank.exists_pRank (by norm_num : 1 < 3) L
  rw [h, pow_one] at hE
  rw [← hE]
  exact Subgroup.card_dvd_of_le hEL

end CFSG.LocalAnalysis.UniquenessCase.UC22.R8107Odd

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_one_le_pRank_of_dvd {X : Type} [Group X] [Finite X] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Nat.card X) : 1 ≤ CFSG.Open.pRank p (⊤ : Subgroup X) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' (G := X) p hd
  have hle : Subgroup.zpowers h ≤ (⊤ : Subgroup X) := le_top
  have hcard : Nat.card (Subgroup.zpowers h) = p ^ 1 := by
    rw [Nat.card_zpowers, hh, pow_one]
  refine CFSG.SectionRank.le_pRank hp.one_lt hle ?_ hcard
  refine ⟨IsMulCommutative.of_comm (fun a b => ?_), fun x hx => ?_⟩
  · refine Subtype.ext ?_
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 a.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 b.2
    show (a : X) * (b : X) = (b : X) * (a : X)
    rw [← hi, ← hj]
    exact (Commute.zpow_zpow_self h i j).eq
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← hi]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hh, pow_orderOf_eq_one,
      one_zpow]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup

public theorem w183br4_exists_e9_of_two_le_pRank {X : Type} [Group X] [Finite X]
    (h : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X)) :
    ∃ E : Subgroup X, IsElemAbelian 3 E ∧ Nat.card E = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨E, -, hE, hcard⟩ :=
    CFSG.SectionRank.exists_pRank (p := 3) (by norm_num) (⊤ : Subgroup X)
  obtain ⟨D, hD⟩ := Sylow.exists_subgroup_card_pow_prime 3 (G := E) (n := 2)
    (by rw [hcard]; exact pow_dvd_pow 3 h)
  refine ⟨D.map E.subtype, ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩, ?_⟩
  · obtain ⟨_, ⟨x, -, rfl⟩⟩ := a
    obtain ⟨_, ⟨y, -, rfl⟩⟩ := b
    apply Subtype.ext
    change (x : X) * y = y * x
    exact congrArg Subtype.val (hE.1.is_comm.comm x y)
  · rintro _ ⟨x, -, rfl⟩
    exact hE.2 x x.2
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hD]
    norm_num

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.RankThree.OddKernel
open Subgroup
open CFSG.SectionRank
open scoped Pointwise
variable {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.out1517_of_data421_aux_card_le (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    {B H : Subgroup G} (hB : CFSG.Open.IsElemAbelian p B) (hBH : B ≤ H) :
    Nat.card B ≤ p ^ CFSG.Open.pRank p H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (show IsPGroup p B from fun x =>
    ⟨1, by rw [pow_one]; exact Subtype.ext (hB.2 x x.2)⟩).exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (CFSG.SectionRank.le_pRank hp.one_lt hBH hB hk)

end CFSG.RankThree.OddKernel

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup

public theorem pca_pRank_le_map {G K : Type} [Group G] [Finite G] [Group K] [Finite K] {p : ℕ} (hp : 1 < p)
    (f : G →* K) {T : Subgroup G} (hinj : ∀ x ∈ T, f x = 1 → x = 1) :
    CFSG.Open.pRank p T ≤ CFSG.Open.pRank p (T.map f) := by
  obtain ⟨E, hET, hE, hcard⟩ := CFSG.SectionRank.exists_pRank hp T
  have hE' := hE
  obtain ⟨hcomm, hpow⟩ := hE'
  rw [isMulCommutative_iff] at hcomm
  have hginj : Function.Injective (f.comp E.subtype) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    exact Subtype.ext (hinj _ (hET a.2) ha)
  refine CFSG.SectionRank.le_pRank_of_injective hp hcomm (fun a => Subtype.ext (hpow _ a.2)) hcard
    (f.comp E.subtype) hginj ?_
  rintro _ ⟨a, rfl⟩
  exact mem_map_of_mem f (hET a.2)

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Ronan431.pRank_top_le_of_subgroup (L : Subgroup X) :
    CFSG.Open.pRank 3 (⊤ : Subgroup ↥L) ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
  CFSG.SectionRank.pRank_top_le_of_injective (by norm_num) L.subtype L.subtype_injective

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.p65r3_le_pRank {p : ℕ} (hp : p.Prime) {A K : Subgroup G}
    (hAK : A ≤ K) (hA : IsElemAbelian p A) {k : ℕ} (hcard : Nat.card A = p ^ k) :
    k ≤ pRank p K := CFSG.SectionRank.le_pRank hp.one_lt hAK hA hcard

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118T
open scoped Pointwise
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_eq_of_isElemAbelian_card {p : ℕ} [hp : Fact p.Prime] {R : Subgroup G}
    (hR : IsElemAbelian p R) {k : ℕ} (hk : Nat.card R = p ^ k) : CFSG.Open.pRank p R = k := by
  refine le_antisymm ?_ (CFSG.SectionRank.le_pRank hp.out.one_lt le_rfl hR hk)
  unfold CFSG.Open.pRank
  refine csSup_le ⟨k, R, le_rfl, hR, hk⟩ ?_
  rintro j ⟨E, hER, -, hEc⟩
  have hdvd : p ^ j ∣ p ^ k := by
    rw [← hEc, ← hk]
    exact Subgroup.card_dvd_of_le hER
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 hdvd

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118T

namespace CFSG.HardMathSupport.Timmesfeld.SporadicRank
open CFSG.Open
open CFSG.SectionRank

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card {G : Type} [Group G] [Finite G] {p k : ℕ} (hp : p.Prime)
    (h : ¬ p ^ (k + 1) ∣ Nat.card G) : CFSG.Open.pRank p (⊤ : Subgroup G) ≤ k := by
  have := Fact.mk hp
  refine pRank_le hp.one_lt fun E _ hE => ?_
  have hEp : IsPGroup p E := fun g => ⟨1, by rw [pow_one]; exact Subtype.ext (hE.2 g g.2)⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hEp
  rw [ha]
  refine Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ ?_)
  by_contra hlt
  exact h ((pow_dvd_pow p (not_lt.mp hlt)).trans (ha ▸ Subgroup.card_subgroup_dvd_card E))

end CFSG.HardMathSupport.Timmesfeld.SporadicRank

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
open scoped commutatorElement

public theorem gl65rep_card_comm_le {X : Type*} [Group X] [Finite X] {f : ℕ} (hf : f.Prime)
    {D : Subgroup X} (hD : IsPGroup f D) (hexp : ∀ d ∈ D, d ^ f = 1)
    (hrk : CFSG.Open.pRank f D ≤ 2) (E : Subgroup D) (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) :
    Nat.card E ≤ f ^ 2 := by
  have : Fact f.Prime := ⟨hf⟩
  have hel : IsElemAbelian f E :=
    ⟨⟨⟨fun a b => Subtype.ext (hE a a.2 b b.2)⟩⟩, fun x _ => Subtype.ext (hexp x x.2)⟩
  have hel' : IsElemAbelian f (E.map D.subtype) :=
    CFSG.SectionRank.isElemAbelian_map hel D.subtype
  have hED : E.map D.subtype ≤ D := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hcard : Nat.card (E.map D.subtype) = Nat.card E :=
    Subgroup.card_map_of_injective Subtype.val_injective
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hD.to_le hED)
  have hk2 : k ≤ 2 := (CFSG.SectionRank.le_pRank hf.one_lt hED hel' hk).trans hrk
  rw [← hcard, hk]
  exact Nat.pow_le_pow_right hf.pos hk2

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.exists_elemAbelian_card_pow_of_le_pRank' {G : Type} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H : Subgroup G} {k : ℕ}
    (hk : k ≤ CFSG.Open.pRank p H) :
    ∃ E : Subgroup G, E ≤ H ∧ CFSG.Open.IsElemAbelian p E ∧ Nat.card E = p ^ k := by
  obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank hp.out.one_lt H
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p
    (hcard ▸ pow_dvd_pow p hk)
  have := hE.1
  have hF' : CFSG.Open.IsElemAbelian p F :=
    ⟨⟨⟨fun a b => Subtype.ext (mul_comm' (a : E) b)⟩⟩,
      fun x _ => Subtype.ext (by rw [Subgroup.coe_pow, hE.2 x x.2, Subgroup.coe_one])⟩
  refine ⟨F.map E.subtype, (Subgroup.map_subtype_le F).trans hEH,
    CFSG.SectionRank.isElemAbelian_map hF' _, ?_⟩
  rw [Subgroup.card_map_of_injective Subtype.val_injective, hF]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.GH74.GLS.C3.Layer1.PumpRigid

public theorem _root_.CFSG.ComponentClassification.GrSLit.ASHe.one_le_openPRank_of_mem {Z : Type} [Group Z] [Finite Z] {X : Subgroup Z} {x : Z}
    (hx : x ∈ X) (ho : orderOf x = 2) : 1 ≤ CFSG.Open.pRank 2 X := by
  have hx2 : x ^ 2 = 1 := (orderOf_eq_prime_iff.mp ho).1
  have helem : CFSG.Open.IsElemAbelian 2 (Subgroup.zpowers x) := by
    refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => ?_⟩
    · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hi, ← hj]
      exact (Commute.zpow_zpow_self x i j).eq
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx2, one_zpow]
  exact CFSG.SectionRank.le_pRank Nat.one_lt_two (Subgroup.zpowers_le.mpr hx) helem
    (by rw [Nat.card_zpowers, ho]; rfl)

end CFSG.GH74.GLS.C3.Layer1.PumpRigid

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s11_TenP_pRank_bot {p : ℕ} (hp : 1 < p) :
    CFSG.Open.pRank p (⊥ : Subgroup G) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine CFSG.SectionRank.pRank_le hp ?_
  intro E hE _
  have hE' : E = ⊥ := le_bot_iff.1 hE
  simp [hE']

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem r875le_three_dvd_card_of_two_le_pRank {G : Type} [Group G] [Finite G]
    {X : Subgroup G} (h : 2 ≤ CFSG.Open.pRank 3 X) : 3 ∣ Nat.card X := by
  obtain ⟨E, hEX, hE, hEcard⟩ := CFSG.SectionRank.exists_pRank (p := 3) (by norm_num) X
  have h3E : 3 ∣ Nat.card E := by
    rw [hEcard]
    exact dvd_trans (by norm_num : 3 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 h)
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEX).toEquiv] at h3E
  exact h3E.trans (Subgroup.card_subgroup_dvd_card (E.subgroupOf X))

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.ClassicalGroups.SLnThreeLocal
open CFSG.Open

public theorem le_pRank_of_pi_zpowers {G : Type*} [Group G] [Finite G] {M : Type*}
    [CommGroup M] {p : ℕ} [Fact p.Prime] {t : M} (ht : orderOf t = p) {k : ℕ} {H : Subgroup G}
    (f : (Fin k → Subgroup.zpowers t) →* G) (hf : Function.Injective f) (hH : f.range ≤ H) :
    k ≤ pRank p H := by
  refine CFSG.SectionRank.le_pRank_of_injective (Fact.out : p.Prime).one_lt
    (fun a b => mul_comm a b) (fun a => ?_) ?_ f hf hH
  · funext i
    have h := pow_card_eq_one' (G := Subgroup.zpowers t) (x := a i)
    rwa [Nat.card_zpowers, ht] at h
  · rw [Nat.card_pi]
    simp [Nat.card_zpowers, ht]

end CFSG.ClassicalGroups.SLnThreeLocal

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_sq_dvd_card_of_two_le_pRank {X : Type} [Group X] [Finite X]
    {q : ℕ} (hq : q.Prime) {H : Subgroup X} (hr : 2 ≤ CFSG.Open.pRank q H) :
    q ^ 2 ∣ Nat.card H := by
  obtain ⟨E, hE, -, hEcard⟩ := CFSG.SectionRank.exists_pRank hq.one_lt H
  have hdiv : q ^ 2 ∣ q ^ CFSG.Open.pRank q H := pow_dvd_pow q hr
  rw [← hEcard] at hdiv
  exact hdiv.trans (Subgroup.card_dvd_of_le hE)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem stepC_pRank_centralizer_le {M : Subgroup G} {x : G} (hxM : x ∈ M) {k : ℕ}
    (h : CFSG.Open.pRank 3 (centralizer ({x} : Set G)) ≤ k) :
    CFSG.Open.pRank 3 (centralizer ({(⟨x, hxM⟩ : ↥M)} : Set ↥M)) ≤ k := by
  refine le_trans (CFSG.SectionRank.pRank_le_map (by norm_num) M.subtype M.subtype_injective _)
    (le_trans (CFSG.SectionRank.pRank_mono (by norm_num) ?_) h)
  rintro _ ⟨c, hc, rfl⟩
  exact mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hc))

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem stepC_pRank_top_le {q : ℕ} (hq : 1 < q) (M : Subgroup G) :
    CFSG.Open.pRank q (⊤ : Subgroup ↥M) ≤ CFSG.Open.pRank q M := by
  have h := CFSG.SectionRank.pRank_le_map hq M.subtype M.subtype_injective ⊤
  rwa [Subgroup.map_top, Subgroup.range_subtype] at h

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.ComponentClassification.AS81.Sec3
open Subgroup
open CFSG.Open
open scoped Pointwise

public theorem _root_.CFSG.Timmesfeld.Bridge.Asc72.otg2_isElemAbelian_map {H G' : Type} [Group H] [Group G'] (f : H →* G') {X : Subgroup H}
    (hX : IsElemAbelian 2 X) : IsElemAbelian 2 (X.map f) := CFSG.SectionRank.isElemAbelian_map hX _

end CFSG.ComponentClassification.AS81.Sec3

namespace CFSG.QuasithinUnique.Id2519
open CFSG.Open
variable {X : Type} [Group X] [Finite X] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.pRank_le_one_of_sylow_isCyclic (hp : p.Prime)
    (h : ∀ P : Sylow p X, IsCyclic ↥(P : Subgroup X)) : CFSG.Open.pRank p (⊤ : Subgroup X) ≤ 1 := by
  refine CFSG.SectionRank.pRank_le hp.one_lt ?_
  intro E _ hE
  have hpE : IsPGroup p E := fun x => ⟨1, Subtype.ext (by simpa using hE.2 x x.2)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hEP⟩ := hpE.exists_le_sylow
  have hcycP : IsCyclic ↥(P : Subgroup X) := h P
  have hcyc : IsCyclic ↥E := by
    have : IsCyclic ↥(E.subgroupOf (P : Subgroup X)) := Subgroup.isCyclic _
    exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hEP).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hEP).surjective
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = Nat.card E := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := Subtype.ext (by simpa using hE.2 g g.2)
  have hdvd : Nat.card E ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hgp
  rw [pow_one]
  exact Nat.le_of_dvd hp.pos hdvd

end CFSG.QuasithinUnique.Id2519

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.pRank_centre_barO2_normalClosure_le_one_aux_rank {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y} {q : ℕ}
    (hq : q.Prime) (h : ¬ q ^ 2 ∣ Nat.card K) : CFSG.Open.pRank q K ≤ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  refine CFSG.SectionRank.pRank_le hq.one_lt ?_
  intro E hEK hE
  have hEp : IsPGroup q E := fun x => ⟨1, Subtype.ext (by simpa using hE.2 x x.2)⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hEp
  have hdvd : q ^ j ∣ Nat.card K := hj ▸ Subgroup.card_dvd_of_le hEK
  have hj1 : j ≤ 1 := by
    by_contra hj2
    push Not at hj2
    exact h ((pow_dvd_pow q hj2).trans hdvd)
  rw [hj]
  exact Nat.pow_le_pow_right hq.pos hj1

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.Quasithin.H13.L1296

public theorem _root_.CFSG.ComponentClassification.FooteLit.succ_le_open_pRank_of_commute {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {E H : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian p E) {r : ℕ} (hEcard : Nat.card E = p ^ r) {b : G}
    (hbc : ∀ e ∈ E, Commute e b) (hbp : b ^ p = 1) (hbE : b ∉ E) (hEH : E ≤ H)
    (hbH : b ∈ H) : r + 1 ≤ CFSG.Open.pRank p H := by
  have : Fact p.Prime := ⟨hp⟩
  have hb1 : b ≠ 1 := fun h => hbE (h ▸ one_mem E)
  have hbord : orderOf b = p := orderOf_eq_prime hbp hb1
  have hcomm : ∀ (e : E) (c : Subgroup.zpowers b),
      Commute (E.subtype e) ((Subgroup.zpowers b).subtype c) := by
    rintro e ⟨c, k, rfl⟩
    exact (hbc e e.2).zpow_right k
  let f : E × Subgroup.zpowers b →* G :=
    MonoidHom.noncommCoprod E.subtype (Subgroup.zpowers b).subtype hcomm
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨e, c⟩ hx
    have hx' : (e : G) * c = 1 := hx
    have hcE : (c : G) ∈ E := by
      rw [eq_inv_of_mul_eq_one_right hx']
      exact inv_mem e.2
    have hc1 : c = 1 := by
      by_contra hc
      have htop := zpowers_eq_top_of_prime_card (G := Subgroup.zpowers b)
        (by rw [Nat.card_zpowers, hbord]) hc
      have hbmem : (⟨b, Subgroup.mem_zpowers b⟩ : Subgroup.zpowers b) ∈ Subgroup.zpowers c :=
        htop ▸ Subgroup.mem_top _
      obtain ⟨m, hm⟩ := hbmem
      apply hbE
      have : (c : G) ^ m = b := congrArg Subtype.val hm
      rw [← this]
      exact zpow_mem hcE m
    rw [hc1, OneMemClass.coe_one, mul_one] at hx'
    have he1 : e = 1 := Subtype.ext hx'
    rw [he1, hc1]
    rfl
  have hEc := hE.1
  refine CFSG.SectionRank.le_pRank_of_injective hp.one_lt (A := E × Subgroup.zpowers b) ?_ ?_ ?_
    f hf ?_
  · rintro ⟨e₁, c₁⟩ ⟨e₂, c₂⟩
    refine Prod.ext (mul_comm' e₁ e₂) ?_
    obtain ⟨c₁, k₁, rfl⟩ := c₁
    obtain ⟨c₂, k₂, rfl⟩ := c₂
    exact Subtype.ext (Commute.zpow_zpow_self b k₁ k₂).eq
  · rintro ⟨e, c⟩
    refine Prod.ext (Subtype.ext (hE.2 e e.2)) ?_
    obtain ⟨c, k, rfl⟩ := c
    apply Subtype.ext
    change (b ^ k) ^ p = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hbp, one_zpow]
  · rw [Nat.card_prod, hEcard, Nat.card_zpowers, hbord, pow_succ]
  · rintro _ ⟨⟨e, c⟩, rfl⟩
    obtain ⟨c, k, rfl⟩ := c
    exact H.mul_mem (hEH e.2) (zpow_mem hbH k)

end CFSG.Quasithin.H13.L1296

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.Quasithin.A1b
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.PartOne.Sec12Two.pRank_le_evenRank_of_isTwoLocal [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {H : Subgroup G}
    (hH : IsTwoLocal H) : pRank p H ≤ evenRank G := by
  refine le_csSup ?_ ⟨p, H, hp, hp2, hH, rfl⟩
  refine ⟨Nat.card G, ?_⟩
  rintro k ⟨q, K, hq, -, -, rfl⟩
  obtain ⟨E, -, -, hE⟩ := CFSG.SectionRank.exists_pRank hq.one_lt K
  have h1 : q ^ pRank q K ≤ Nat.card G :=
    hE ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card E)
  exact (Nat.lt_pow_self hq.one_lt).le.trans h1

end CFSG.Quasithin.A1b

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1

public theorem card_le_four_of_pRank_le {G : Type} [Group G] [Finite G]
    (h : CFSG.Open.pRank 2 (⊤ : Subgroup G) ≤ 2) (E : Subgroup G)
    (hE1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hE2 : ∀ a ∈ E, a ^ 2 = 1) :
    Nat.card E ≤ 4 := by
  have hP : IsPGroup 2 E := fun x => ⟨1, Subtype.ext (by simpa using hE2 x x.2)⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hEA : CFSG.Open.IsElemAbelian 2 E := ⟨⟨⟨fun a b => Subtype.ext (hE1 _ a.2 _ b.2)⟩⟩, hE2⟩
  have hk2 : k ≤ CFSG.Open.pRank 2 (⊤ : Subgroup G) :=
    CFSG.SectionRank.le_pRank (by norm_num) le_top hEA hk
  rw [hk]
  calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (hk2.trans h)
    _ = 4 := by norm_num

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.pRank_ge_of_elemAbelian_card {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : 1 < p) {H E : Subgroup G}
    {k : ℕ} (hE : E ≤ H) (hEa : IsElemAbelian p E) (hk : Nat.card E = p ^ k) :
    k ≤ CFSG.Open.pRank p H := CFSG.SectionRank.le_pRank hp hE hEa hk

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem pRank_le_two_of_card_cube [Finite G] {p : ℕ} (hp : p.Prime) {T : Subgroup G}
    (hT : Nat.card T = p ^ 3) (hnab : ∃ x ∈ T, ∃ y ∈ T, x * y ≠ y * x) :
    CFSG.Open.pRank p T ≤ 2 := by
  obtain ⟨A, hAT, hA, hAc⟩ := CFSG.SectionRank.exists_pRank hp.one_lt T
  by_contra h
  have hle : p ^ CFSG.Open.pRank p T ≤ p ^ 3 := by
    rw [← hAc, ← hT]
    exact Subgroup.card_le_of_le hAT
  have h3 : CFSG.Open.pRank p T = 3 := by
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega
  have hAT' : A = T := Subgroup.eq_of_le_of_card_ge hAT (by rw [hT, hAc, h3])
  obtain ⟨x, hx, y, hy, hxy⟩ := hnab
  rw [← hAT'] at hx hy
  exact hxy (congrArg Subtype.val (hA.1.is_comm.comm (⟨x, hx⟩ : A) ⟨y, hy⟩))

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.Open
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s13_one_le_pRank_of_dvd {Y : Type} [Group Y] [Finite Y] (A : Subgroup Y) {q : ℕ}
    (hq : q.Prime) (h : q ∣ Nat.card A) : 1 ≤ CFSG.Open.pRank q A := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) q h
  have hxq : (x.1 : Y) ^ q = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    exact congrArg Subtype.val this
  have hel : IsElemAbelian q (Subgroup.zpowers x.1) := by
    refine ⟨inferInstance, ?_⟩
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxq, one_zpow]
  exact CFSG.SectionRank.le_pRank hq.one_lt ((Subgroup.zpowers_le).2 x.2) hel
    (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx, pow_one])

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.RankThreeTheoremC.L28.OutThree

public theorem one_le_pRank_three_top {X : Type} [Group X] [Finite X] (h : 3 ∣ Nat.card X) :
    1 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h
  have hA : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hg]
  have : IsCyclic (Subgroup.zpowers g) := isCyclic_of_prime_card hA
  refine CFSG.SectionRank.le_pRank (by norm_num) le_top
    ⟨IsCyclic.isMulCommutative, fun x hx => ?_⟩ (k := 1) (by rw [hA, pow_one])
  have h1 := pow_card_eq_one' (G := Subgroup.zpowers g) (x := ⟨x, hx⟩)
  rw [hA] at h1
  exact congrArg Subtype.val h1

end CFSG.LocalAnalysis.RankThreeTheoremC.L28.OutThree

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KOB
open Subgroup

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.Y10F.center_centerQuot_eq_bot {X : Type} [Group X] (hX : CFSG.Open.IsQuasisimple X) :
    Subgroup.center (X ⧸ Subgroup.center X) = ⊥ := by
  obtain ⟨hcomm, hs⟩ := hX
  have : Group.IsPerfect X := (Group.isPerfect_def).2 hcomm
  have hp : Group.IsPerfect (X ⧸ Subgroup.center X) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center X))
      (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (X ⧸ Subgroup.center X))
    with h | h
  · exact h
  · exfalso
    have hbot : commutator (X ⧸ Subgroup.center X) = ⊥ := by
      rw [commutator_def, commutator_eq_bot_iff_le_centralizer]
      intro a _
      rw [Subgroup.mem_centralizer_iff]
      intro b _
      exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top a)) b
    have htop : (⊤ : Subgroup (X ⧸ Subgroup.center X)) = ⊥ := by
      rw [← (Group.isPerfect_def).1 hp, hbot]
    obtain ⟨a, b, hab⟩ := hs.exists_pair_ne
    exact hab ((Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)).trans
      (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)).symm)

end CFSG.LocalAnalysis.UniquenessCase.UC22.KOB

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
open scoped Matrix commutatorElement

public theorem d4r_exists_elem {A : Type*} [Group A] [Finite A] {H : Subgroup A} {n : ℕ}
    (h : n ≤ CFSG.Open.pRank 3 H) : ∃ E ≤ H, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ n := by
  obtain ⟨E, hEH, hE, hc⟩ := CFSG.SectionRank.exists_pRank (by norm_num : 1 < 3) H
  have hd : 3 ^ n ∣ Nat.card E := by rw [hc]; exact pow_dvd_pow 3 h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 3 hd
  have hin : Function.Injective E.subtype := E.subtype_injective
  refine ⟨K.map E.subtype, (Subgroup.map_subtype_le K).trans hEH, ⟨⟨⟨?_⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    change (a : A) * b = b * a
    exact congrArg Subtype.val (hE.1.is_comm.comm a b)
  · rintro _ ⟨a, ha, rfl⟩
    exact hE.2 _ a.2
  · rw [Subgroup.card_map_of_injective hin, hK]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.Quasithin.H13.Ch4.CentK

public theorem pRank_quotient_two_top {Y : Type} [Group Y] [Finite Y] (N : Subgroup Y)
    [N.Normal] (hN : IsPGroup 2 N) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.Open.pRank p (⊤ : Subgroup (Y ⧸ N)) = CFSG.Open.pRank p (⊤ : Subgroup Y) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ Nat.card N := by
    intro h
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 hN
    rw [hk] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  exact CFSG.SectionRank.pRank_quotient_eq N hnd

end CFSG.Quasithin.H13.Ch4.CentK

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_pRank3_eq_one_of_card {X : Type} [Group X] [Finite X]
    (h3 : 3 ∣ Nat.card X) (h9 : ¬ 9 ∣ Nat.card X) :
    CFSG.Open.pRank 3 (⊤ : Subgroup X) = 1 := by
  refine le_antisymm ?_ (s15_Three_one_le_pRank_of_dvd Nat.prime_three h3)
  by_contra h
  have h2 : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) := by omega
  have hle : 3 ^ CFSG.Open.pRank 3 (⊤ : Subgroup X) ∣ Nat.card X := by
    obtain ⟨E, -, hE, hEcard⟩ :=
      CFSG.SectionRank.exists_pRank (p := 3) (by norm_num) (⊤ : Subgroup X)
    rw [← hEcard]
    exact Subgroup.card_subgroup_dvd_card E
  exact h9 (by
    have hpow : 3 ^ 2 ∣ 3 ^ CFSG.Open.pRank 3 (⊤ : Subgroup X) := Nat.pow_dvd_pow 3 h2
    simpa using hpow.trans hle)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13
open CFSG.Open

public theorem _root_.CFSG.Quasithin.H13.KG68.card_le_of_isElemAbelian_of_twoRank_le {X : Type} [Group X] [Finite X] {r : ℕ} (h : twoRank X ≤ r)
    {E : Subgroup X} (hE : IsElemAbelian 2 E) : Nat.card E ≤ 2 ^ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (G92.isPGroup_two_of_elem hE).exists_card_eq
  have h1 := CFSG.SectionRank.le_pRank Nat.one_lt_two le_top hE hk
  rw [hk]
  exact Nat.pow_le_pow_right (by norm_num) (h1.trans h)

end CFSG.Quasithin.H13

namespace CFSG.RankThree.PartTwo.Sec17.C174

public theorem three_dvd_card_of_two_le_pRank {X : Type} [Group X] [Finite X]
    (hr : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X)) : 3 ∣ Nat.card X := by
  obtain ⟨E, -, -, hE⟩ := CFSG.SectionRank.exists_pRank (p := 3) (by norm_num) (⊤ : Subgroup X)
  have h9 : 3 ^ 2 ∣ Nat.card E := by
    rw [hE]
    exact pow_dvd_pow 3 hr
  exact ((dvd_pow_self 3 two_ne_zero).trans h9).trans (Subgroup.card_subgroup_dvd_card E)

end CFSG.RankThree.PartTwo.Sec17.C174

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {M : Type*} [Group M] [Finite M] {p : ℕ}

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.Quasithin.H13.S127.L34C
open CFSG.Open
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.l119_center_quot_map (hKq : CFSG.Open.IsQuasisimple K) {W : Subgroup K} [W.Normal]
    (hWZ : W ≤ Subgroup.center K) :
    Subgroup.center (K ⧸ W) = (Subgroup.center K).map (QuotientGroup.mk' W) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective W g
    refine ⟨x, ?_, rfl⟩
    have hxZ : (x : K ⧸ Subgroup.center K) ∈ Subgroup.center (K ⧸ Subgroup.center K) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
      have hk := Subgroup.mem_center_iff.mp hg (QuotientGroup.mk' W k)
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq] at hk
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      exact hWZ hk
    rw [LocalAnalysis.GLTheoremA.Y10F.center_centerQuot_eq_bot hKq, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hxZ
    exact hxZ
  · rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective W g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz k]

end CFSG.Quasithin.H13.S127.L34C

namespace CFSG.ComponentClassification.AschbacherStrongEmbedding.Lemma34
open CFSG.Open
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem pRank_map_mulEquiv [Finite G] [Finite G'] (e : G ≃* G') (A : Subgroup G) :
    pRank 2 (A.map e.toMonoidHom) = pRank 2 A := by
  apply le_antisymm
  · have h := CFSG.SectionRank.pRank_le_map (p := 2) (by norm_num) e.symm.toMonoidHom
      e.symm.injective (A.map e.toMonoidHom)
    rwa [Subgroup.map_map, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G by
      ext; simp, Subgroup.map_id] at h
  · exact CFSG.SectionRank.pRank_le_map (p := 2) (by norm_num) e.toMonoidHom e.injective A

end CFSG.ComponentClassification.AschbacherStrongEmbedding.Lemma34

namespace CFSG.ComponentClassification.AschbacherTheorem3
open CFSG.Open
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

public theorem card_eq_two_pow_pRank {E : Subgroup X} (hE : Open.IsElemAbelian 2 E) :
    Nat.card E = 2 ^ pRank 2 E := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE2 : IsPGroup 2 E := fun x => ⟨1, Subtype.ext (by
    rw [Subgroup.coe_pow, pow_one, Subgroup.coe_one]; exact hE.2 _ x.2)⟩
  obtain ⟨k, hk⟩ := hE2.exists_card_eq
  have h1 : k ≤ pRank 2 E := CFSG.SectionRank.le_pRank one_lt_two le_rfl hE hk
  have h2 : pRank 2 E ≤ k := CFSG.SectionRank.pRank_le one_lt_two fun F hFE _ => by
    rw [← hk]
    exact Subgroup.card_le_of_le hFE
  rw [hk, le_antisymm h1 h2]

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.ComponentClassification.Asc76.L26
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem exists_four_le {R : Subgroup G} (h : 1 < Open.pRank 2 R) :
    ∃ E : Subgroup G, E ≤ R ∧ Nat.card E = 4 ∧ IsElemAbelian 2 E := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hFR, hFe, hFcard⟩ := CFSG.SectionRank.exists_pRank one_lt_two R
  have hdvd : 2 ^ 2 ∣ Nat.card F := by
    rw [hFcard]
    exact pow_dvd_pow 2 h
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  refine ⟨K.map F.subtype, (map_subtype_le K).trans hFR, ?_, ?_⟩
  · rw [card_map_of_injective F.subtype_injective, hK]
    norm_num
  · have := hFe.1
    refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
    · obtain ⟨a', ha', ha⟩ := a.2
      obtain ⟨b', hb', hb⟩ := b.2
      apply Subtype.ext
      change (a : G) * b = b * a
      rw [← ha, ← hb]
      exact congrArg Subtype.val (mul_comm' a' b')
    · obtain ⟨x', -, rfl⟩ := hx
      exact hFe.2 _ x'.2

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG.LocalAnalysis.GLTheoremA.S9
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pRank_mono {q : ℕ} (hq : q.Prime) {P P' : Subgroup G} (h : P ≤ P') :
    CFSG.Open.pRank q P ≤ CFSG.Open.pRank q P' := by
  obtain ⟨E, hEP, hE, hcard⟩ := CFSG.SectionRank.exists_pRank hq.one_lt P
  exact CFSG.SectionRank.le_pRank hq.one_lt (hEP.trans h) hE hcard

end CFSG.LocalAnalysis.GLTheoremA.S9

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.ThreeRankCls
open CFSG.Open
open CFSG.SectionRank

public theorem two_le_pRank_of_equiv {S G : Type} [Group S] [Finite S] [Group G] [Finite G]
    (e : S ≃* G) (h : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup G)) : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  rw [pRank_top_eq_of_mulEquiv (by norm_num : 1 < 3) e]
  exact h

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.ThreeRankCls

namespace CFSG.ComponentClassification.AS81.Sec2
open Subgroup
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_map {U : Subgroup G} (hU : IsElemAbelian 2 U) (f : G →* G) :
    IsElemAbelian 2 (U.map f) := CFSG.SectionRank.isElemAbelian_map hU _

end CFSG.ComponentClassification.AS81.Sec2

namespace CFSG.HardMathSupport.Timmesfeld.Coordinator

public theorem pRank_eq_zero_of_not_dvd {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : ¬ p ∣ Nat.card H) : CFSG.Open.pRank p H = 0 := by
  obtain ⟨E, hEH, -, hcard⟩ := CFSG.SectionRank.exists_pRank hp.one_lt H
  by_contra hk
  apply hH
  have h1 : p ∣ Nat.card E := by rw [hcard]; exact dvd_pow_self p hk
  exact h1.trans (Subgroup.card_dvd_of_le hEH)

end CFSG.HardMathSupport.Timmesfeld.Coordinator

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12

public theorem ne_bot_of_one_le_pRank {Y : Type} [Group Y] [Finite Y] {q : ℕ} (hq : 1 < q)
    {F : Subgroup Y} (hF : 1 ≤ CFSG.Open.pRank q F) : F ≠ ⊥ := by
  rintro rfl
  obtain ⟨E, hE, -, hc⟩ := CFSG.SectionRank.exists_pRank hq (⊥ : Subgroup Y)
  rw [le_bot_iff.mp hE, Subgroup.card_bot] at hc
  exact (Nat.one_lt_pow (by omega) hq).ne' hc.symm

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12

namespace CFSG.Quasithin.H13.NQCat.LieThompson
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_map {H : Type*} [Group H] (f : G →* H) {E : Subgroup G}
    (hE : IsElemAbelian 2 E) : IsElemAbelian 2 (E.map f) := CFSG.SectionRank.isElemAbelian_map hE _

end CFSG.Quasithin.H13.NQCat.LieThompson

namespace CFSG.HardMathSupport.Malle.OvergroupTransport
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

public theorem le_pRank_of_elemAbelian {p : ℕ} (hp : 1 < p) {H E : Subgroup Y} {k : ℕ}
    (hEH : E ≤ H) (hE : IsElemAbelian p E) (hcard : Nat.card E = p ^ k) : k ≤ pRank p H :=
  CFSG.SectionRank.le_pRank hp hEH hE hcard

end CFSG.HardMathSupport.Malle.OvergroupTransport

namespace CFSG.AGLEmbedding.KFactProofs.GLBCoreNormalizer
open CFSG.Open
variable {K : Type*} [Group K] [Finite K] {p : ℕ}

public theorem one_le_pRank_of_dvd (hp : p.Prime) {T : Subgroup K} (h : p ∣ Nat.card T) :
    1 ≤ pRank p T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  have hxo : orderOf (x : K) = p := by
    rw [Subgroup.orderOf_coe, hx]
  have hxp : (x : K) ^ p = 1 := by
    rw [← hxo]
    exact pow_orderOf_eq_one _
  have hel : IsElemAbelian p (Subgroup.zpowers (x : K)) := by
    refine ⟨inferInstance, fun z hz => ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
  exact CFSG.SectionRank.le_pRank hp.one_lt (Subgroup.zpowers_le.2 x.2) hel
    (by rw [Nat.card_zpowers, hxo, pow_one])

end CFSG.AGLEmbedding.KFactProofs.GLBCoreNormalizer

namespace CFSG.Quasithin.Vol2.Ch10.SecB
open CFSG.Open
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

public theorem one_le_pRank_zpowers {p : ℕ} (hp : p.Prime) {c : X} (hc : orderOf c = p) :
    1 ≤ CFSG.Open.pRank p (Subgroup.zpowers c) := by
  refine CFSG.SectionRank.le_pRank hp.one_lt le_rfl ⟨inferInstance, fun x hx => ?_⟩ (k := 1)
    (by rw [Nat.card_zpowers, hc, pow_one])
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hc, pow_orderOf_eq_one,
    one_zpow]

end CFSG.Quasithin.Vol2.Ch10.SecB

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.Open
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_map {H : Type*} [Group H] (φ : G →* H) {E : Subgroup G}
    (hE : IsElemAbelian 2 E) : IsElemAbelian 2 (E.map φ) := CFSG.SectionRank.isElemAbelian_map hE _

end CFSG.ComponentClassification.GMS78

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4

public theorem card_le_two_pow_pRank {G : Type*} [Group G] [Finite G] {E H : Subgroup G} (hEH : E ≤ H)
    (hE : CFSG.Open.IsElemAbelian 2 E) : Nat.card E ≤ 2 ^ CFSG.Open.pRank 2 H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE2 : IsPGroup 2 E := fun x => ⟨1, Subtype.ext (by
    rw [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    exact hE.2 _ x.2)⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hE2
  rw [hn]
  exact Nat.pow_le_pow_right two_pos (CFSG.SectionRank.le_pRank one_lt_two hEH hE hn)

end CFSG.LocalAnalysis.EvenBN.TrialityD4
