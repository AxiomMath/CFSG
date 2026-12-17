module

public import Mathlib.GroupTheory.PGroup

namespace CFSG.RankThree.OddKernel
open Subgroup
variable {G : Type*} [Group G]

public theorem inf_eq_bot_of_odd [Finite G] {A N : Subgroup G} (hA : IsPGroup 2 A)
    (hN : Odd (Nat.card N)) :
    A ⊓ N = ⊥ := by
  refine disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard ?_)
  obtain ⟨k, hk⟩ := hA.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hN)

end CFSG.RankThree.OddKernel

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem exists_orderOf_eq_two [Finite G] {K : Subgroup G} (hK : IsPGroup 2 K)
    (hK1 : K ≠ ⊥) : ∃ z ∈ K, orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hK1 (Subgroup.card_eq_one.mp (by rw [hn, pow_zero]))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 2
    (by rw [hn]; exact dvd_pow_self 2 hn0)
  exact ⟨z, z.2, by rw [Subgroup.orderOf_coe, hz]⟩

end CFSG.ABGTheoremB

namespace CFSG

public theorem eq_bot_of_normal_isPGroup_of_isSimpleGroup {H : Type*} [Group H] [Finite H]
    [IsSimpleGroup H] (hnonab : ∃ a b : H, a * b ≠ b * a) {N : Subgroup H} [N.Normal]
    (hN : IsPGroup 2 N) : N = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h
  · exfalso
    subst h
    have hH2 : IsPGroup 2 H := hN.of_equiv Subgroup.topEquiv
    have : Nontrivial (Subgroup.center H) := hH2.center_nontrivial
    have hZ : Subgroup.center H ≠ ⊥ := by
      intro hbot
      obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center H)
      have hzbot : (z : H) ∈ (⊥ : Subgroup H) := hbot ▸ z.2
      exact hz (Subtype.ext (Subgroup.mem_bot.mp hzbot))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center H) with hc | hc
    · exact hZ hc
    · obtain ⟨a, b, hab⟩ := hnonab
      exact hab ((Subgroup.center_eq_top_iff.mp hc).is_comm.comm a b)

end CFSG

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec6.G2Syl.IASL2
open Subgroup
variable {G : Type*} [Group G]

public theorem isPGroup_zpowers_two {a : G} {k : ℕ} (h : a ^ (2 ^ k) = 1) :
    IsPGroup 2 (zpowers a) :=
  IsPGroup.of_card_dvd_pow (n := k) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one h)

end CFSG.GH74.GLS.Stage1.Thm3.Sec6.G2Syl.IASL2

namespace CFSG.OddStandard.Solomon75

public theorem eq_one_of_mem_of_mem_odd {G : Type*} [Group G] (L V : Subgroup G)
    (hL : Odd (Nat.card L)) (hV : IsPGroup 2 V) {x : G} (hxV : x ∈ V) (hxL : x ∈ L) :
    x = 1 := by
  obtain ⟨k, hk⟩ := hV ⟨x, hxV⟩
  have h1 : x ^ 2 ^ k = 1 := by
    simpa using congrArg Subtype.val hk
  have h2 : x ^ Nat.card L = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (G := L) (x := ⟨x, hxL⟩))
  have h3 := pow_gcd_eq_one.2 ⟨h1, h2⟩
  have hcop : Nat.Coprime (2 ^ k) (Nat.card L) :=
    (Nat.coprime_two_left.2 hL).pow_left k
  rwa [hcop.gcd_eq_one, pow_one] at h3

end CFSG.OddStandard.Solomon75

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

public theorem exists_pow_eq_one_of_mem {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hH : IsPGroup p H) {x : G} (hx : x ∈ H) : ∃ k : ℕ, x ^ p ^ k = 1 := by
  obtain ⟨k, hk⟩ := hH ⟨x, hx⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG.Quasithin.RonanF13

public theorem inf_eq_bot_of_odd {K : Type*} [Group K] {T D : Subgroup K} (hT : IsPGroup 2 T) (hDodd : Odd (Nat.card D)) :
    T ⊓ D = ⊥ := by
  have hfin : Finite ↥D :=
    Nat.finite_of_card_ne_zero (fun h0 => by rw [h0] at hDodd; exact absurd hDodd (by decide))
  have h1 : IsPGroup 2 ↥(T ⊓ D) := hT.to_le inf_le_left
  have hfinI : Finite ↥(T ⊓ D) := Finite.of_injective (Subgroup.inclusion (inf_le_right : T ⊓ D ≤ D))
    (Subgroup.inclusion_injective _)
  obtain ⟨m, hm⟩ := h1.exists_card_eq
  have hdvd : Nat.card ↥(T ⊓ D) ∣ Nat.card D :=
    Subgroup.card_dvd_of_le (inf_le_right : T ⊓ D ≤ D)
  rw [hm] at hdvd
  rcases m with _ | m
  · exact (Subgroup.card_eq_one).mp (by simpa using hm)
  · exfalso
    have h2 : 2 ∣ Nat.card D := (dvd_pow_self 2 (Nat.succ_ne_zero m)).trans hdvd
    exact (Nat.not_even_iff_odd.mpr hDodd) (even_iff_two_dvd.mpr h2)

end CFSG.Quasithin.RonanF13

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_subgroupOf {T C : Subgroup G} (hT3 : IsPGroup 3 T) (hTC : T ≤ C) :
    IsPGroup 3 (T.subgroupOf C) :=
  hT3.of_surjective (Subgroup.subgroupOfEquivOfLe hTC).symm.toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hTC).symm.surjective

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.CGT.Timmesfeld75

public theorem odd_card_center {K : Type*} [Group K] [Finite K]
    (hO2 : ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥) :
    Odd (Nat.card (Subgroup.center K)) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have h2 : 2 ∣ Nat.card (Subgroup.center K) := even_iff_two_dvd.1 hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center K) 2 h2
  have hz' : orderOf (z : K) = 2 := by rw [Subgroup.orderOf_coe]; exact hz
  have hle : Subgroup.zpowers (z : K) ≤ Subgroup.center K := by
    rw [Subgroup.zpowers_le]; exact z.2
  have hn := Subgroup.normal_of_le_center hle
  have hp : IsPGroup 2 (Subgroup.zpowers (z : K)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz']; norm_num)
  have h1 := hO2 _ hn hp
  have : (z : K) ∈ Subgroup.zpowers (z : K) := Subgroup.mem_zpowers _
  rw [h1, Subgroup.mem_bot] at this
  rw [this, orderOf_one] at hz'
  exact absurd hz' (by norm_num)

end CFSG.CGT.Timmesfeld75

namespace CFSG.Quasithin.H13.L32A.HeisMod
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem isPGroup_two (hW2 : ∀ w : W, w * w = 1) : IsPGroup 2 W := fun w =>
  ⟨1, by rw [pow_one, sq]; exact hW2 w⟩

end CFSG.Quasithin.H13.L32A.HeisMod

namespace CFSG.EvenSporadicStandard.Fin76b

public theorem isPGroup_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] {P₁ : Subgroup G₁}
    {P₂ : Subgroup G₂} (h₁ : IsPGroup 2 P₁) (h₂ : IsPGroup 2 P₂) :
    IsPGroup 2 (P₁.prod P₂) := by
  intro g
  obtain ⟨k₁, hk₁⟩ := h₁ ⟨g.1.1, g.2.1⟩
  obtain ⟨k₂, hk₂⟩ := h₂ ⟨g.1.2, g.2.2⟩
  refine ⟨k₁ + k₂, Subtype.ext (Prod.ext ?_ ?_)⟩
  · have := congrArg Subtype.val hk₁
    have h' : g.1.1 ^ 2 ^ k₁ = 1 := by simpa using this
    show g.1.1 ^ 2 ^ (k₁ + k₂) = 1
    rw [pow_add, pow_mul, h', one_pow]
  · have := congrArg Subtype.val hk₂
    have h' : g.1.2 ^ 2 ^ k₂ = 1 := by simpa using this
    show g.1.2 ^ 2 ^ (k₁ + k₂) = 1
    rw [add_comm, pow_add, pow_mul, h', one_pow]

end CFSG.EvenSporadicStandard.Fin76b

namespace CFSG.Timmesfeld.Bridge.RootClosure
variable {K : Type*} [Group K]

public theorem orderOf_mk_eq_of_odd {P : Subgroup K} [P.Normal] (hP : IsPGroup 2 P) {g : K}
    (hg : Odd (orderOf g)) : orderOf (QuotientGroup.mk' P g) = orderOf g := by
  refine Nat.dvd_antisymm (orderOf_map_dvd _ g) ?_
  set k := orderOf (QuotientGroup.mk' P g)
  have hk : g ^ k ∈ P := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨n, hn⟩ := hP ⟨g ^ k, hk⟩
  have hn' : (g ^ k) ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have hodd : Odd (orderOf (g ^ k)) := hg.of_dvd_nat (orderOf_pow_dvd k)
  have h1 : orderOf (g ^ k) = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right n (Nat.coprime_two_right.2 hodd))
      (orderOf_dvd_of_pow_eq_one hn')
  exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.1 h1)

end CFSG.Timmesfeld.Bridge.RootClosure

namespace CFSG

public theorem eq_one_of_isPGroup_of_pow_odd {H : Type*} [Group H] (hH : IsPGroup 2 H) {x : H}
    {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hH x
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  have hd := orderOf_dvd_of_pow_eq_one hx
  rw [hj] at hd
  rcases j with _ | j
  · exact orderOf_eq_one_iff.mp (by simpa using hj)
  · exact absurd (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero j)) hd)
      (Nat.not_even_iff_odd.mpr hn ∘ even_iff_two_dvd.mpr)

end CFSG

namespace CFSG.KC.SylowReps
open Subgroup

public theorem isPGroup_zpowers {X : Type*} [Group X] {p k : ℕ} (hp : p.Prime) {x : X}
    (hx : x ^ (p ^ k) = 1) : IsPGroup p (zpowers x) := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hx)
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hj])

end CFSG.KC.SylowReps

namespace CFSG

public theorem exists_pow_two_pow_eq_one {Γ : Type*} [Group Γ] {P : Subgroup Γ} (hP : IsPGroup 2 P) {x : Γ}
    (hx : x ∈ P) : ∃ k : ℕ, x ^ 2 ^ k = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

end CFSG

namespace CFSG

public theorem eq_one_of_odd_of_mem {X : Type*} [Group X] {P : Subgroup X}
    (hP : IsPGroup 2 P) {x : X} (hx : x ∈ P) (hodd : Odd (orderOf x)) : x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  have hk' : x ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have hd : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk'
  have h1 : orderOf x = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)) hd
  exact orderOf_eq_one_iff.mp h1

end CFSG

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3

public theorem isPGroup_zpowers_of_pow_eq_one (hq : q.Prime) {N : Type*} [Group N] {g : N} {n : ℕ}
    (h : g ^ q ^ n = 1) : IsPGroup q (zpowers g) := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).1 (orderOf_dvd_of_pow_eq_one h)
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hk])

end CFSG.FeitThompson

namespace CFSG.RankThree.S4Free

public theorem eq_one_of_pow_three {G : Type*} [Group G] {P : Subgroup G} (hP : IsPGroup 2 P)
    {x : G} (hx : x ∈ P) (hx3 : x ^ 3 = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
  have : x ^ Nat.gcd (2 ^ k) 3 = 1 := pow_gcd_eq_one.2 ⟨hk', hx3⟩
  rwa [hcop.gcd_eq_one, pow_one] at this

end CFSG.RankThree.S4Free

namespace CFSG.Quasithin.H13.L619
open scoped commutatorElement
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.R3c16.eq_one_of_isPGroup_two_of_threePow {X : Type*} [Group X] {S : Subgroup X} (hS : IsPGroup 2 S) {x : X}
    (hx : x ∈ S) {k : ℕ} (hk : x ^ 3 ^ k = 1) : x = 1 := by
  obtain ⟨b, hb⟩ := hS ⟨x, hx⟩
  have hb' : x ^ 2 ^ b = 1 := by simpa using congrArg Subtype.val hb
  have h1 : orderOf x ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ 2 ^ b := orderOf_dvd_of_pow_eq_one hb'
  have hcop : Nat.Coprime (3 ^ k) (2 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  have : orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)

end CFSG.Quasithin.H13.L619

namespace CFSG.EvenSmallLie.UnitarySix.LemmaQ
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isPGroup_subgroupOf {p : ℕ} {Q Y : Subgroup G} (hQ : IsPGroup p Q) :
    IsPGroup p (Q.subgroupOf Y) := by
  intro g
  obtain ⟨k, hk⟩ := hQ ⟨(g : Y), g.2⟩
  refine ⟨k, ?_⟩
  ext
  simpa using congrArg (fun z : Q => ((z : G))) hk

end CFSG.EvenSmallLie.UnitarySix.LemmaQ

namespace CFSG.EvenSporadicStandard.HSStd.InvCent
open Subgroup
variable {G : Type*} [Group G]

public theorem inf_centralizer_ne_bot [Finite G] {W : Subgroup G} (hW2 : IsPGroup 2 ↥W) (hW1 : W ≠ ⊥) :
    W ⊓ centralizer (W : Set G) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial ↥W := (Subgroup.nontrivial_iff_ne_bot W).2 hW1
  have : Nontrivial (Subgroup.center ↥W) := hW2.center_nontrivial
  obtain ⟨c, hc1⟩ := exists_ne (1 : Subgroup.center ↥W)
  have hx1 : ((c : ↥W) : G) ≠ 1 := by
    intro h1
    exact hc1 (Subtype.ext (Subtype.ext h1))
  refine (Subgroup.ne_bot_iff_exists_ne_one (H := W ⊓ centralizer (W : Set G))).2
    ⟨⟨((c : ↥W) : G), (c : ↥W).2, ?_⟩, ?_⟩
  · change ((c : ↥W) : G) ∈ centralizer (W : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 c.2 (⟨w, hw⟩ : ↥W))
  · intro h1
    exact hx1 (congrArg Subtype.val h1)

end CFSG.EvenSporadicStandard.HSStd.InvCent

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb
open scoped commutatorElement
variable {J : Type*} [Group J] {p : ℕ}

public theorem isPGroup_of_pow_eq_one {A : Subgroup J} (hA : ∀ a ∈ A, a ^ p = 1) :
    IsPGroup p A := fun a => ⟨1, Subtype.ext (by simpa using hA a a.2)⟩

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb

namespace CFSG.Quasithin.F112B3
variable {G : Type*} [Group G]

public theorem card_modEq_card_inf_centralizer [Finite G] {S : Subgroup G} {x : G} (hx : x ^ 5 = 1)
    (hS : x ∈ Subgroup.normalizer (S : Set G)) :
    Nat.card S ≡ Nat.card ↥(S ⊓ Subgroup.centralizer {x}) [MOD 5] := by
  have hP : Subgroup.zpowers x ≤ Subgroup.normalizer (S : Set G) := Subgroup.zpowers_le.mpr hS
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hPg : IsPGroup 5 ↥(Subgroup.zpowers x) := by
    rw [IsPGroup.iff_card]
    rcases (Nat.dvd_prime h5.out).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact ⟨0, by rw [Nat.card_zpowers, h]; rfl⟩
    · exact ⟨1, by rw [Nat.card_zpowers, h]; rfl⟩
  let _ : MulAction ↥(Subgroup.zpowers x) ↥S :=
    { smul := fun y s => ⟨(y : G) * s * (y : G)⁻¹,
        ((Subgroup.mem_normalizer_iff.mp (hP y.2)) s).mp s.2⟩
      one_smul := fun s => Subtype.ext (by
        show ((1 : ↥(Subgroup.zpowers x)) : G) * s.1 * ((1 : ↥(Subgroup.zpowers x)) : G)⁻¹ = s.1
        simp)
      mul_smul := fun a b s => Subtype.ext (by
        show ((a * b : ↥(Subgroup.zpowers x)) : G) * s.1 * ((a * b : ↥(Subgroup.zpowers x)) : G)⁻¹ =
          (a : G) * ((b : G) * s.1 * (b : G)⁻¹) * (a : G)⁻¹
        simp [mul_assoc]) }
  have hmod := hPg.card_modEq_card_fixedPoints ↥S
  have hfix : Nat.card (MulAction.fixedPoints ↥(Subgroup.zpowers x) ↥S) =
      Nat.card ↥(S ⊓ Subgroup.centralizer {x}) := by
    refine Nat.card_congr
      { toFun := fun s => ⟨(s.1 : G), s.1.2, Subgroup.mem_centralizer_iff.mpr fun h hh => by
          rw [Set.mem_singleton_iff.mp hh]
          have := congrArg Subtype.val (s.2 ⟨x, Subgroup.mem_zpowers x⟩)
          have h2 : x * (s.1 : G) * x⁻¹ = s.1 := this
          rw [mul_inv_eq_iff_eq_mul] at h2
          exact h2⟩
        invFun := fun s => ⟨⟨s.1, s.2.1⟩, fun y => Subtype.ext (by
          show (y : G) * s.1 * (y : G)⁻¹ = s.1
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
          have hc : (s.1 : G) * x = x * s.1 :=
            (Subgroup.mem_centralizer_iff.mp s.2.2 x (Set.mem_singleton x)).symm
          rw [← hn, mul_inv_eq_iff_eq_mul]
          exact (Commute.zpow_left hc.symm n).eq)⟩
        left_inv := fun s => rfl
        right_inv := fun s => rfl }
  rw [hfix] at hmod
  exact hmod

end CFSG.Quasithin.F112B3

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup
open scoped commutatorElement
variable {Γ₀ : Type*} [Group Γ₀]

public theorem isPGroup_subgroupOf {p : ℕ} {P : Subgroup Γ₀} (hP : IsPGroup p ↥P) (N : Subgroup Γ₀) :
    IsPGroup p ↥(P.subgroupOf N) := by
  intro x
  obtain ⟨k, hk⟩ := hP ⟨((x : ↥N) : Γ₀), x.2⟩
  exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.BenderGlauberman
open CFSG
open scoped BigOperators
open scoped Pointwise
universe u
variable {S : Type u} [Group S] [Fintype S]

omit [Fintype S] in
/-- The cyclic subgroup generated by a central element is normal. -/
public theorem zpowers_central_normal (z : S) (hz : z ∈ Subgroup.center S) :
    (Subgroup.zpowers z).Normal where
  conj_mem := by
    intro x hx g
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    have hcomm : Commute g z := (commute_iff_eq g z).mpr (Subgroup.mem_center_iff.mp hz g)
    have hzpow : g * z ^ k = z ^ k * g := (hcomm.zpow_right k).eq
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
      rw [hzpow, mul_inv_cancel_right]⟩

end CFSG.BenderGlauberman

namespace CFSG.LargeExtraspecial.S4
open Subgroup
variable {X : Type*} [Group X] [Finite X]

public theorem inf_eq_bot_of_odd_of_isPGroup {F P : Subgroup X} (hF : Odd (Nat.card F))
    (hP : IsPGroup 2 P) : F ⊓ P = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine (disjoint_of_coprime_natCard ?_).eq_bot
  rw [hn]
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hF)

end CFSG.LargeExtraspecial.S4

namespace CFSG

public theorem isPGroup_of_mul_self {Q : Type*} [Group Q] {A : Subgroup Q} (hA : ∀ q ∈ A, q * q = 1) :
    IsPGroup 2 A := fun q => ⟨1, Subtype.ext (by rw [pow_one, pow_two]; exact hA q q.2)⟩

end CFSG

namespace CFSG.RankThree.PartTwo.Census.FourGroup
open scoped Matrix
variable {G : Type*} [Group G]

public theorem isPGroup_closure_pair {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hab : a * b = b * a) :
    IsPGroup 2 (Subgroup.closure ({a, b} : Set G)) := by
  have hcomm : ({a, b} : Set G).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have hcc := Subgroup.closure_le_centralizer_centralizer ({a, b} : Set G)
  have hsq : ∀ g ∈ Subgroup.closure ({a, b} : Set G), g ^ 2 = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    | one => exact one_pow 2
    | mul x y hx hy ihx ihy =>
      have hxy : Commute x y :=
        Set.centralizer_centralizer_comm_of_comm hcomm _ (hcc hx) _ (hcc hy)
      rw [hxy.mul_pow, ihx, ihy, one_mul]
    | inv x _ ihx => rw [inv_pow, ihx, inv_one]
  intro g
  exact ⟨1, Subtype.ext (by simpa using hsq g g.2)⟩

end CFSG.RankThree.PartTwo.Census.FourGroup

namespace CFSG.Quasithin.SBc8

public theorem exists_coboundary_of_odd_index {X A : Type} [Group X] [Finite X] [Group A]
    [Finite A] (hAc : ∀ a b : A, a * b = b * a) (hA2 : IsPGroup 2 A) (act : X → A →* A)
    {P : Subgroup X} (hodd : ¬ 2 ∣ P.index) (δ : X → A)
    (hδ : ∀ x y : X, δ (x * y) = act x (δ y) * δ x) (hP : ∀ p ∈ P, δ p = 1) :
    ∃ m : A, ∀ x : X, δ x = act x m * m⁻¹ := by
  classical
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hA2
  have hcop : (Nat.card A).Coprime P.index := by
    rw [hk]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).pow_left k
  let _ : CommGroup A := { ‹Group A› with mul_comm := hAc }
  have : Fintype (X ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (X ⧸ P) = P.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hcoset : ∀ x p : X, p ∈ P → δ (x * p) = δ x := fun x p hp => by
    rw [hδ, hP p hp, map_one, one_mul]
  have hperm : ∀ g : X, ∏ i : X ⧸ P, δ (g * i.out) = ∏ i : X ⧸ P, δ i.out := by
    intro g
    have h1 : ∀ i : X ⧸ P, δ (g * i.out) = δ (g • i).out := fun i => by
      have hq : (QuotientGroup.mk (g • i).out : X ⧸ P) = QuotientGroup.mk (g * i.out) := by
        rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
      calc δ (g * i.out)
          = δ ((g • i).out * ((g • i).out⁻¹ * (g * i.out))) := by rw [mul_inv_cancel_left]
        _ = δ (g • i).out := hcoset _ _ (QuotientGroup.eq.mp hq)
    simp_rw [h1]
    exact Equiv.prod_comp (MulAction.toPerm g) (fun i : X ⧸ P => δ i.out)
  set m₀ : A := ∏ i : X ⧸ P, δ i.out with hm₀
  have hconj : ∀ g : X, act g m₀ * δ g ^ P.index = m₀ := by
    intro g
    have h2 : act g m₀ = ∏ i : X ⧸ P, (δ (g * i.out) * (δ g)⁻¹) := by
      rw [hm₀, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hδ g i.out, mul_inv_cancel_right]
    rw [h2, Finset.prod_mul_distrib, hperm g, Finset.prod_const, Finset.card_univ, hcard, inv_pow,
      inv_mul_cancel_right]
  obtain ⟨m, hm⟩ := (powCoprime hcop).surjective m₀⁻¹
  rw [powCoprime_apply] at hm
  refine ⟨m, fun x => (powCoprime hcop).injective ?_⟩
  have h3 : (act x m * m⁻¹) ^ P.index = (act x m₀)⁻¹ * m₀ := by
    rw [mul_pow, inv_pow, ← map_pow, hm, map_inv, inv_inv]
  rw [powCoprime_apply, powCoprime_apply, h3]
  exact eq_inv_mul_of_mul_eq (hconj x)

end CFSG.Quasithin.SBc8

namespace CFSG.RankThree.GF2n.Smith81.S81Z

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.kd_isPGroup_two {H : Type*} [Group H] (A : Subgroup H) (hsq : ∀ a ∈ A, a ^ 2 = 1) :
    IsPGroup 2 A := fun x =>
  ⟨1, Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one, pow_one]; exact hsq x x.2)⟩

end CFSG.RankThree.GF2n.Smith81.S81Z

namespace CFSG.AGLEmbeddingD2.Tits.GN516
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isPGroup_two_of_sq {V : Subgroup G} (h : ∀ x ∈ V, x ^ 2 = 1) :
    IsPGroup 2 V := by
  intro g
  exact ⟨1, Subtype.ext (by simpa using h (g : G) g.2)⟩

end CFSG.AGLEmbeddingD2.Tits.GN516

namespace CFSG.LieType.Ree
variable {G : Type*} [Group G]

public theorem isPGroup_subgroupOf {p : ℕ} {H J : Subgroup G} (hJH : J ≤ H) (hJ : IsPGroup p J) :
    IsPGroup p (J.subgroupOf H) :=
  hJ.of_equiv (Subgroup.subgroupOfEquivOfLe hJH).symm

end CFSG.LieType.Ree

namespace CFSG.LocalAnalysis.GLTheoremA.H301B.Co2Syl

public theorem isPGroup_zpowers_three {G : Type*} [Group G] {a : G} (ha : a ^ 3 = 1) :
    IsPGroup 3 (Subgroup.zpowers a) :=
  IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one ha)

end CFSG.LocalAnalysis.GLTheoremA.H301B.Co2Syl

namespace CFSG

public theorem eq_one_of_pow_three_of_isPGroup {G : Type*} [Group G] (hG : IsPGroup 2 G) {w : G}
    (h3 : w ^ 3 = 1) : w = 1 := by
  obtain ⟨m, hm⟩ := hG w
  exact (pow_eq_one_iff_of_coprime (Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 2 3))).1
    ⟨hm, h3⟩

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.Item21Res9Proof
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_zpowers_of_pow {g : G} {k : ℕ} (hg : g ^ 3 ^ k = 1) :
    IsPGroup 3 (zpowers g) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg)
  exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])

end CFSG.RankThree.PartTwo.Sec21.Item21Res9Proof
