module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace CFSG
end CFSG
open CFSG

/-!
# p-core

This file ...
-/

open scoped Pointwise

variable (p : ℕ) (G : Type*) [Group G]

/-- The set of normal `p`-subgroups of `G`. -/
@[expose]
public def CFSG.normalPSubgroups : Set (Subgroup G) :=
  {K : Subgroup G | K.Normal ∧ IsPGroup p K}

/-- The `p`-core of `G`: the supremum of all normal `p`-subgroups. -/
@[expose]
public def CFSG.pCore : Subgroup G :=
  sSup {K : Subgroup G | K.Normal ∧ IsPGroup p K}

/-- The set of normal subgroups of `G` whose order is coprime to `p`. -/
@[expose]
public def CFSG.normalPPrimeSubgroups : Set (Subgroup G) :=
  {K : Subgroup G | K.Normal ∧ Nat.Coprime p (Nat.card K)}

/-- The `p'`-core of `G`: the supremum of all normal subgroups of order coprime to `p`. -/
@[expose]
public def CFSG.pPrimeCore : Subgroup G :=
  sSup {K : Subgroup G | K.Normal ∧ Nat.Coprime p (Nat.card K)}

public instance CFSG.prime_factors_attach_fact_inst (p : (Nat.card G).primeFactors.attach) : Fact (Nat.Prime p.1.1) :=
  ⟨Nat.prime_of_mem_primeFactors p.1.2⟩

namespace CFSG.Glauberman

/-- The top subgroup of `S`, mapped into `G`, is `S` itself. -/
public lemma _root_.CFSG.map_top_subtype_eq (S : Subgroup G) : (⊤ : Subgroup ↥S).map S.subtype = S := by
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, hx_eq⟩
    exact hx_eq ▸ y.2
  · intro hx
    exact Subgroup.mem_map.mpr ⟨⟨x, hx⟩, by simp, rfl⟩

end CFSG.Glauberman

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I2611.isPGroup_center_of_pPrimeCore_eq_bot' {Y : Type*} [Group Y] [Finite Y] {p : ℕ}
    (hp : p.Prime) (h : CFSG.pPrimeCore p Y = ⊥) : IsPGroup p (Subgroup.center Y) := by
  intro z
  obtain ⟨a, m, hpm, hn⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (z : Y)).ne' p hp.ne_one
  refine ⟨a, Subtype.ext ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : Y, y = (z : Y) ^ p ^ a := ⟨_, rfl⟩
  have hyc : y ∈ Subgroup.center Y := hy ▸ Subgroup.pow_mem _ z.2 _
  have hym : y ^ m = 1 := by rw [hy, ← pow_mul, ← hn, pow_orderOf_eq_one]
  have hcop : Nat.Coprime p (Nat.card (Subgroup.zpowers y)) := by
    rw [Nat.card_zpowers]
    exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hym)
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hN : (Subgroup.zpowers y).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hnc : n ∈ Subgroup.center Y := (Subgroup.zpowers_le.2 hyc) hn
    rw [Subgroup.mem_center_iff.1 hnc g, mul_inv_cancel_right]
    exact hn
  have hle : Subgroup.zpowers y ≤ CFSG.pPrimeCore p Y := le_sSup ⟨hN, hcop⟩
  rw [h] at hle
  have h1 : y = 1 := Subgroup.mem_bot.1 (hle (Subgroup.mem_zpowers y))
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← hy, h1]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThreeEvenClassification.Helpers
universe u

public theorem _root_.CFSG.RankThreeCoreUniqueness.Helpers.normal_pGroup_le_pCore {G : Type u} [Group G] (prime : ℕ)
    (subgroup : Subgroup G) (hnormal : subgroup.Normal)
    (hpgroup : IsPGroup prime subgroup) : subgroup ≤ pCore prime G :=
  le_sSup ⟨hnormal, hpgroup⟩

end CFSG.RankThreeEvenClassification.Helpers

namespace CFSG.Walter.Suzuki
variable {M : Type*} [Group M] [Finite M]

omit [Finite M] in
public theorem _root_.CFSG.ComponentClassification.UnbalancedGS.le_pPrimeCore_two_of_normal_odd {N : Subgroup M} (hN : N.Normal) (hodd : Odd (Nat.card N)) :
    N ≤ CFSG.pPrimeCore 2 M :=
  le_sSup ⟨hN, Nat.coprime_two_left.mpr hodd⟩

end CFSG.Walter.Suzuki

namespace CFSG.Quasithin.H13.NF314ptA312

public theorem _root_.CFSG.Quasithin.SBc17.card_eq_quot_mul_pCore {Q : Type} [Group Q] (B : Subgroup Q) :
    Nat.card ↥B = Nat.card (↥B ⧸ CFSG.pCore 2 ↥B) * Nat.card (CFSG.pCore 2 ↥B) := by
  rw [mul_comm, ← Subgroup.card_mul_index (CFSG.pCore 2 ↥B)]
  rfl

end CFSG.Quasithin.H13.NF314ptA312

namespace CFSG.RankThree.OddKernel

public theorem _root_.CFSG.Assembly.Dichotomy.CentralizerContainment.le_pCore_assembly {p : ℕ} {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    (hNp : IsPGroup p N) : N ≤ CFSG.pCore p G :=
  le_sSup ⟨hN, hNp⟩

end CFSG.RankThree.OddKernel

namespace CFSG.StandardType
variable {L' : Type} [Group L']

public theorem conj_apply_mulAut (a : MulAut L') (x : L') :
    MulAut.conj (a x) = a * MulAut.conj x * a⁻¹ := by
  ext g
  simp only [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]

end CFSG.StandardType

namespace CFSG.CGT.PushingUp
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Stellmacher.PU.L3YC.le_pCore_two' {N : Subgroup G} (hN : N.Normal) (hp : IsPGroup 2 N) :
    N ≤ pCore 2 G :=
  le_sSup ⟨hN, hp⟩

end CFSG.CGT.PushingUp

namespace CFSG.Quasithin.SBc15.L3

end CFSG.Quasithin.SBc15.L3

namespace CFSG.OddStandard.L2Ree

public lemma _root_.CFSG.factorization_two_two_mul_odd {w : ℕ} (hw : Odd w) : (2 * w).factorization 2 = 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw.not_two_dvd_nat (dvd_zero 2)
  rw [Nat.factorization_mul (by norm_num) hw0, add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hw.not_two_dvd_nat, add_zero]

end CFSG.OddStandard.L2Ree

namespace CFSG.GroupTheory

public theorem odd_card_center_of_pCore {L : Type} [Group L] [Finite L]
    (h : CFSG.pCore 2 L = ⊥) : Odd (Nat.card (Subgroup.center L)) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.center L)) 2 h2
  set N := Subgroup.zpowers (z : L)
  have hN2 : IsPGroup 2 ↥N := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz, pow_one])
  have hNn : N.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hc : g * (z : L) = (z : L) * g := (Subgroup.mem_center_iff.mp z.2 g)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have : g * (z : L) ^ k * g⁻¹ = (z : L) ^ k := by
      rw [(Commute.zpow_right (show Commute g (z : L) from hc) k).eq, mul_assoc, mul_inv_cancel,
        mul_one]
    rw [this]
    exact Subgroup.zpow_mem_zpowers _ _
  have hle : N ≤ CFSG.pCore 2 L := le_sSup ⟨hNn, hN2⟩
  rw [h] at hle
  have hz1 : (z : L) = 1 := Subgroup.mem_bot.mp (hle (Subgroup.mem_zpowers _))
  have : z = 1 := Subtype.ext hz1
  rw [this, orderOf_one] at hz
  omega

end CFSG.GroupTheory

namespace CFSG

public theorem characteristic_map_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {N : Subgroup X} (hN : N.Characteristic) : (N.map e.toMonoidHom).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h := Subgroup.mem_comap.mp
    ((Subgroup.characteristic_iff_le_comap.mp hN) ((e.trans φ).trans e.symm) hx)
  exact ⟨_, h, by simp⟩

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10Gen

public theorem _root_.CFSG.gold_comm_of_sq_eq_one {V : Type*} [Group V] (h : ∀ v : V, v ^ 2 = 1) :
    ∀ a b : V, a * b = b * a := by
  intro a b
  have ha : a * a = 1 := by simpa [pow_two] using h a
  have hb : b * b = 1 := by simpa [pow_two] using h b
  have hab : (a * b) * (a * b) = 1 := by simpa [pow_two] using h (a * b)
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hainv, hbinv]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10Gen

namespace CFSG.BenderSuzuki.External
universe u

public theorem hkt_pCore_lt_sup_zpowers_of_not_mem
    {Q : Type u} [Group Q] {q : ℕ} {x : Q}
    (hx_not : x ∉ pCore q Q) :
    pCore q Q < (pCore q Q ⊔ Subgroup.zpowers x : Subgroup Q) := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro hsup_eq
  exact hx_not (by
    have hx_zpow : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    have hx_sup : x ∈ (pCore q Q ⊔ Subgroup.zpowers x : Subgroup Q) :=
      show x ∈ (pCore q Q ⊔ Subgroup.zpowers x : Subgroup Q) from
        (le_sup_right : Subgroup.zpowers x ≤
          (pCore q Q ⊔ Subgroup.zpowers x : Subgroup Q)) hx_zpow
    rw [← hsup_eq] at hx_sup
    exact hx_sup)

end CFSG.BenderSuzuki.External

namespace CFSG.ComponentClassification.Sol78

public theorem _root_.CFSG.ComponentClassification.CatFactsSmall.A10.le_pPrimeCore_of_coprime {Q : Type*} [Group Q] {N : Subgroup Q} (hN : N.Normal)
    (hodd : Nat.Coprime 2 (Nat.card N)) : N ≤ pPrimeCore 2 Q :=
  le_sSup ⟨hN, hodd⟩

end CFSG.ComponentClassification.Sol78

section
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

/-- If `N` is a nontrivial subgroup of a finite group, then `|G/N| < |G|`. -/
public theorem CFSG.card_quotient_lt_of_ne_bot (N : Subgroup G) (hN_ne_bot : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  classical
  have hN_one_lt : 1 < Nat.card (↥N) :=
    (Subgroup.one_lt_card_iff_ne_bot (H := N)).2 hN_ne_bot
  -- `|G| = |G/N| * |N|`.
  have hcard : Nat.card G = Nat.card (G ⧸ N) * Nat.card (↥N) := by
    simpa using (Subgroup.card_eq_card_quotient_mul_card_subgroup (α := G) (s := N))
  -- Since `|N| > 1`, multiplication strictly increases.
  have : Nat.card (G ⧸ N) * 1 < Nat.card (G ⧸ N) * Nat.card (↥N) :=
    Nat.mul_lt_mul_of_pos_left hN_one_lt (Nat.card_pos (α := G ⧸ N))
  simpa [hcard] using this

end

section

public theorem CFSG.subgroupOf_le_pPrimeCore_map_local
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {K H : Subgroup G} (hKH : K ≤ H) [hKN : (K.subgroupOf H).Normal]
    (hcop : Nat.Coprime p (Nat.card K)) :
    K ≤ (pPrimeCore p ↥H).map H.subtype := by
  have hcard : Nat.card (K.subgroupOf H) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hcop' : Nat.Coprime p (Nat.card (K.subgroupOf H)) := by
    rw [hcard]
    exact hcop
  have hsub : K.subgroupOf H ≤ pPrimeCore p ↥H := le_sSup ⟨hKN, hcop'⟩
  simpa [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hKH] using
    (Subgroup.map_mono (f := H.subtype) hsub)

end

namespace CFSG.RankThree.PerfectCover
open Subgroup

public theorem isPGroup_three_center_of_pPrimeCore_eq_bot {X : Type} [Group X] [Finite X]
    (hO : CFSG.pPrimeCore 3 X = ⊥) : IsPGroup 3 (center X) := by
  intro g
  have hz : (g : X) ∈ center X := g.2
  set z : X := (g : X) with hzdef
  have hzpos : orderOf z ≠ 0 := (orderOf_pos z).ne'
  have hpow : orderOf z = 3 ^ (orderOf z).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hzpos
    intro d hd hdvd
    by_contra hne
    have hdne : d ≠ 3 := hne
    set w : X := z ^ (orderOf z / d) with hwdef
    have hw_ord : orderOf w = d := orderOf_pow_orderOf_div hzpos hdvd
    have hwc : w ∈ center X := (center X).pow_mem hz _
    have hnorm : (Subgroup.zpowers w).Normal := by
      constructor
      intro n hn g'
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      have hc : Commute g' w := Subgroup.mem_center_iff.1 hwc g'
      have : g' * w ^ k * g'⁻¹ = w ^ k := by
        rw [(hc.zpow_right k).eq, mul_inv_cancel_right]
      rw [this]
      exact hn
    have hcop : Nat.Coprime 3 (Nat.card (Subgroup.zpowers w)) := by
      rw [Nat.card_zpowers, hw_ord]
      exact (Nat.coprime_primes Nat.prime_three hd).2 (Ne.symm hdne)
    have hle : Subgroup.zpowers w ≤ CFSG.pPrimeCore 3 X :=
      le_sSup ⟨hnorm, hcop⟩
    rw [hO] at hle
    have hw1 : w = 1 := Subgroup.mem_bot.1 (hle (Subgroup.mem_zpowers w))
    rw [hw1, orderOf_one] at hw_ord
    exact hd.one_lt.ne' hw_ord.symm
  refine ⟨(orderOf z).primeFactorsList.length, ?_⟩
  have : z ^ (3 ^ (orderOf z).primeFactorsList.length) = 1 := by
    rw [← hpow]
    exact pow_orderOf_eq_one z
  exact Subtype.ext this

end CFSG.RankThree.PerfectCover

namespace CFSG.ComponentClassification.CatFactsSmall

public theorem _root_.CFSG.ComponentClassification.CatFactsL4U4.eq_bot_of_commutator_eq_of_isPGroup {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {R : Subgroup G} [Finite R] (hR : IsPGroup p R) (hperf : ⁅R, R⁆ = R) : R = ⊥ := by
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries R).1 hR.isNilpotent
  have : ∀ k, R.lowerCentralSeries k = R := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.lowerCentralSeries_succ, ih, hperf]
  rw [← this n, hn]

end CFSG.ComponentClassification.CatFactsSmall

namespace CFSG

public theorem _root_.CFSG.ASVolI.burnsideKB_eq_bot_of_isPGroup_two_of_odd {G : Type*} [Group G] [Finite G] {Z : Subgroup G}
    (hZ2 : IsPGroup 2 Z) (hodd : Odd (Nat.card Z)) : Z = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hZ2.exists_card_eq
  rcases n with _ | n
  · rw [pow_zero] at hn
    exact Subgroup.eq_bot_of_card_eq _ hn
  · rw [hn, pow_succ] at hodd
    exact absurd (even_two.mul_left _) (Nat.not_even_iff_odd.mpr hodd)

end CFSG

namespace CFSG.GroupTheory

public theorem pCore_two_eq_bot_of_card_eq_three_basm {T : Type*} [Group T]
    (h3 : Nat.card T = 3) : CFSG.pCore 2 T = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold CFSG.pCore
  rw [sSup_eq_bot]
  intro K hK
  obtain ⟨-, hK2⟩ := hK
  have hdvd : Nat.card K ∣ 3 := by
    rw [← h3]
    exact Subgroup.card_subgroup_dvd_card K
  rcases hK2.card_eq_or_dvd with h1 | h2
  · exact Subgroup.card_eq_one.mp h1
  · exact absurd (h2.trans hdvd) (by norm_num)

end CFSG.GroupTheory

section
open scoped commutatorElement
variable {G : Type*} [Group G]

public lemma _root_.CFSG.rankThree_card_subgroupOf_eq (H K : Subgroup G) (hHK : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (G := G) (H := H) (K := K) hHK).toEquiv

end

namespace CFSG.Quasithin.Ch1Sec3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.SignalizerFunctorTheorem.McBride.Near.mem_sup_iff_mul_of_le_normalizer' {Q P : Subgroup G} (h : P ≤ Subgroup.normalizer (Q : Set G))
    {x : G} : x ∈ Q ⊔ P ↔ ∃ q ∈ Q, ∃ a ∈ P, x = q * a := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left Q P h, Set.mem_mul]
  constructor
  · rintro ⟨q, hq, a, ha, rfl⟩
    exact ⟨q, hq, a, ha, rfl⟩
  · rintro ⟨q, hq, a, ha, rfl⟩
    exact ⟨q, hq, a, ha, rfl⟩

end CFSG.Quasithin.Ch1Sec3

namespace CFSG.Quasithin.Vol2.Ch11.SecU1.L3I

public theorem _root_.CFSG.GorensteinWalter.normalizer_mem_of_normalizer_subgroupOf {G : Type*} [Group G] {J V : Subgroup G} (hVJ : V ≤ J)
    {n : ↥J} (hn : n ∈ Subgroup.normalizer ((V.subgroupOf J : Subgroup ↥J) : Set ↥J)) :
    (n : G) ∈ Subgroup.normalizer (V : Set G) := by
  have hn' := Subgroup.mem_normalizer_iff.mp hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact Subgroup.mem_subgroupOf.mp ((hn' ⟨x, hVJ hx⟩).mp (Subgroup.mem_subgroupOf.mpr hx))
  · intro hx
    have hxJ : x ∈ J := by
      have h2 : (n : G)⁻¹ * ((n : G) * x * (n : G)⁻¹) * (n : G) ∈ J :=
        J.mul_mem (J.mul_mem (J.inv_mem n.2) (hVJ hx)) n.2
      simpa [mul_assoc] using h2
    have h3 : (⟨x, hxJ⟩ : ↥J) ∈ V.subgroupOf J := by
      rw [hn' ⟨x, hxJ⟩]
      exact Subgroup.mem_subgroupOf.mpr hx
    exact Subgroup.mem_subgroupOf.mp h3

end CFSG.Quasithin.Vol2.Ch11.SecU1.L3I

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.SteinbergCC.le_pCore_of_normal_of_isPGroup {p : ℕ} {N : Subgroup G} (hN : N.Normal) (hp : IsPGroup p N) :
    N ≤ pCore p G :=
  le_sSup ⟨hN, hp⟩

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.StandardType.GGRootNorm
open scoped commutatorElement
variable {K : Type*} {K' : Type*} [Group K] [Group K']

end CFSG.StandardType.GGRootNorm

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf {H K : Subgroup G} {g : G} (hH : g ∈ normalizer (H : Set G))
    (hK : g ∈ normalizer (K : Set G)) : g ∈ normalizer ((H ⊓ K : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff] at hH hK ⊢
  intro h
  exact ⟨fun hh => ⟨(hH h).mp hh.1, (hK h).mp hh.2⟩, fun hh => ⟨(hH h).mpr hh.1, (hK h).mpr hh.2⟩⟩

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.F53.Stellmacher.S29.S29Step6
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.u3l42_decomp {B C : Subgroup G} (h : ∀ b ∈ B, ∀ c ∈ C, b * c = c * b) {w : G}
    (hw : w ∈ B ⊔ C) : ∃ x ∈ B, ∃ y ∈ C, w = x * y := by
  have hBC : B ≤ Subgroup.normalizer (C : Set G) := fun b hb =>
    Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_iff.mpr fun c hc => (h b hb c hc).symm)
  have hw' : w ∈ ((B ⊔ C : Subgroup G) : Set G) := hw
  rw [Subgroup.coe_mul_of_left_le_normalizer_right B C hBC] at hw'
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw'
  exact ⟨x, hx, y, hy, rfl⟩

end CFSG.Quasithin.F53.Stellmacher.S29.S29Step6

namespace CFSG.Sporadic.LySchreier

end CFSG.Sporadic.LySchreier

namespace CFSG.AGLEmbedding.AlternatingFour

public theorem _root_.CFSG.Monster.GMS.mul_comm_of_mul_self_eq_one {X : Type*} [Group X] {a b : X} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b * (a * b) = 1) : a * b = b * a := by
  calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
    _ = b * a := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]

end CFSG.AGLEmbedding.AlternatingFour

namespace CFSG.LocalAnalysis.GLTheoremA.H301B

end CFSG.LocalAnalysis.GLTheoremA.H301B

namespace CFSG.OddStandard.AltStdSec.SwapPartner

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
variable {G : Type*} [Group G] [Finite G]

end CFSG.LocalAnalysis.EvenBN.Common

namespace CFSG.RankThree.PartTwo.Sec21.FF81

public theorem _root_.CFSG.a6vi_isPGroup_zpowers {H : Type} [Group H] {z : H} {e : ℕ} (h : z ^ (3 ^ e) = 1) :
    IsPGroup 3 (Subgroup.zpowers z) := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h)
  exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.Quasithin.MS93.PU
universe u
variable {G : Type u} [Group G]

end CFSG.Quasithin.MS93.PU

namespace CFSG.EvenSmallLie.ThreeTransposition
variable {G : Type} [Group G]

end CFSG.EvenSmallLie.ThreeTransposition

namespace CFSG.ClassicalInvolution.Q3

end CFSG.ClassicalInvolution.Q3

namespace CFSG

open Subgroup in
public theorem mem_conjMap {G : Type*} [Group G] {A : Subgroup G} {g y : G} :
    y ∈ A.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * y * g⁻¹ ∈ A := by
  rw [mem_map_equiv, MulAut.conj_symm_apply, inv_inv]

end CFSG

namespace CFSG
variable {X : Type*} [Group X]

public theorem card_sub_lt_of_lt [Finite X] {V W : Subgroup X} (hVW : V < W) :
    Nat.card X - Nat.card ↥W < Nat.card X - Nat.card ↥V :=
  Nat.sub_lt_sub_left
    (lt_of_lt_of_le (Subgroup.card_lt_of_lt hVW) (Subgroup.card_le_card_group (H := W)))
    (Subgroup.card_lt_of_lt hVW)

end CFSG

namespace CFSG.Quasithin.J4Fam

public theorem le_pCore_two {G : Type*} [Group G] {K : Subgroup G} [K.Normal] (hK : IsPGroup 2 K) :
    K ≤ CFSG.pCore 2 G :=
  le_sSup ⟨inferInstance, hK⟩

end CFSG.Quasithin.J4Fam

namespace CFSG.OddStandard.AltStdSmall4.Prop1
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ComponentClassification.Sol76.Sig.comm_of_sq_eq_one_aux {T : Subgroup G} (hT : ∀ x ∈ T, x ^ 2 = 1) {a b : G} (ha : a ∈ T)
    (hb : b ∈ T) : a * b = b * a := by
  have hi : ∀ w ∈ T, w⁻¹ = w := fun w hw =>
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hT w hw)
  calc a * b = (a * b)⁻¹ := (hi _ (T.mul_mem ha hb)).symm
    _ = b * a := by rw [mul_inv_rev, hi b hb, hi a ha]

end CFSG.OddStandard.AltStdSmall4.Prop1

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
variable {G : Type*} [Group G]

public theorem le_pPrimeCore {p : ℕ} {N : Subgroup G} (hN : N.Normal)
    (hcop : Nat.Coprime p (Nat.card N)) : N ≤ pPrimeCore p G :=
  le_sSup ⟨hN, hcop⟩

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.comm_of_conj' {a b : G} (h : a * b * a⁻¹ = b) : a * b = b * a := by
  calc
    a * b = a * b * a⁻¹ * a := by group
    _ = b * a := by rw [h]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.ComponentClassification.HSFLit.Config
open Subgroup
open scoped Pointwise

end CFSG.ComponentClassification.HSFLit.Config

namespace CFSG

public theorem toAConfig_aux_card {Y : Type} [Group Y] {X H : Subgroup Y} (hHX : H ≤ X) :
    Nat.card ↥(H.subgroupOf X) = Nat.card ↥H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHX).toEquiv

end CFSG

namespace CFSG
open scoped commutatorElement
variable {G : Type*} [Group G] (K : Subgroup G)

public theorem nmh_coe (x : ↥(Subgroup.normalizer (K : Set G))) (k : ↥K) :
    ((K.normalizerMonoidHom x k : ↥K) : G) = (x : G) * k * (x : G)⁻¹ := rfl

end CFSG

namespace CFSG
universe u v

open scoped Classical Pointwise in
public theorem map_centralizer_of_equiv {X : Type u} {Y : Type v} [Group X] [Group Y]
    (f : X ≃* Y) (A : Subgroup X) :
    (Subgroup.centralizer (A : Set X)).map f.toMonoidHom =
      Subgroup.centralizer ((A.map f.toMonoidHom) : Set Y) := by
  apply le_antisymm
  · exact Subgroup.map_centralizer_le_centralizer_image (A : Set X) f.toMonoidHom
  · intro g hg
    refine Subgroup.mem_map.mpr ⟨f.symm g, ?_, f.apply_symm_apply g⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    apply f.injective
    simpa only [map_mul, f.apply_symm_apply] using
      Subgroup.mem_centralizer_iff.mp hg (f a) (Subgroup.mem_map_of_mem _ ha)

end CFSG

namespace CFSG
variable {G : Type*} [Group G]

set_option autoImplicit false in
set_option linter.unusedSectionVars false in
public theorem mem_of_pow_two_mem {J : Subgroup G} {y : G} (hy : Odd (orderOf y)) {n : ℕ}
    (h : y ^ (2 ^ n) ∈ J) : y ∈ J := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    (Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hy))
  rw [← hm]
  exact J.pow_mem h m

end CFSG

namespace CFSG

public theorem inverts_zpow {G : Type*} [Group G] {t y : G} (h : t * y * t⁻¹ = y⁻¹) (m : ℤ) :
    t * y ^ m * t⁻¹ = (y ^ m)⁻¹ := by
  rw [← conj_zpow, h, inv_zpow]

end CFSG

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

public theorem map_conj_eq_of_agree {X : Subgroup G} {y w : G}
    (h : ∀ v ∈ X, y * v * y⁻¹ = w * v * w⁻¹) :
    X.map (MulAut.conj y).toMonoidHom = X.map (MulAut.conj w).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (h v hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, h v hv⟩

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG

public theorem commute_iff_sq_eq_one {M : Type*} [Group M] {a b : M} (ha : a * a = 1) (hb : b * b = 1) :
    Commute a b ↔ (a * b) ^ 2 = 1 := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  rw [pow_two]
  constructor
  · intro h
    rw [mul_assoc, ← mul_assoc b, ← h.eq, mul_assoc, hb, mul_one, ha]
  · intro h
    have e := eq_inv_of_mul_eq_one_left h
    rw [mul_inv_rev, ha', hb'] at e
    exact e

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

public theorem _root_.CFSG.card_subgroup_map_eq_of_injOn {A B : Type*} [Group A] [Group B] (f : A →* B) (S : Subgroup A)
    (hf : Set.InjOn f (S : Set A)) : Nat.card (S.map f) = Nat.card S :=
  Nat.card_image_of_injOn hf

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

namespace CFSG.Quasithin.Stroth
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem s1_relIndex_ne_zero (H K : Subgroup G) : H.relIndex K ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

end CFSG.Quasithin.Stroth

namespace CFSG.LocalAnalysis.SteinbergCD

end CFSG.LocalAnalysis.SteinbergCD

namespace CFSG.LocalAnalysis.GLTheoremA.I142N
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem mem_normalizer_inf {K L : Subgroup G} {a : G} (hK : a ∈ normalizer (K : Set G))
    (hL : a ∈ normalizer (L : Set G)) : a ∈ normalizer ((K ⊓ L : Subgroup G) : Set G) :=
  Subgroup.inf_normalizer_le_normalizer_inf ⟨hK, hL⟩

end CFSG.ABGLocalTools

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Glauberman.conj_mem_centralizer_of_normalizer {S : Subgroup G} {g c : G}
    (hg : g ∈ Subgroup.normalizer (S : Set G)) (hc : c ∈ Subgroup.centralizer (S : Set G)) :
    g * c * g⁻¹ ∈ Subgroup.centralizer (S : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro s hs
  have hs' : g⁻¹ * s * g ∈ S := (Subgroup.mem_normalizer_iff''.mp hg s).mp hs
  have key := hc _ hs'
  calc s * (g * c * g⁻¹) = g * ((g⁻¹ * s * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * s * g)) * g⁻¹ := by rw [key]
    _ = g * c * g⁻¹ * s := by group

end CFSG.Quasithin

namespace CFSG.ComponentClassification.CatLeafProof
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
variable {N : Type*} [Group N]

public theorem commute_of_mem_closure {S T : Set N} (h : ∀ s ∈ S, ∀ t ∈ T, Commute s t) {x y : N}
    (hx : x ∈ Subgroup.closure S) (hy : y ∈ Subgroup.closure T) : Commute x y := by
  have h1 : Subgroup.closure T ≤ Subgroup.centralizer S :=
    (Subgroup.closure_le _).2 fun t ht => Subgroup.mem_centralizer_iff.2 fun s hs =>
      (h s hs t ht).eq
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure T : Set N) :=
    (Subgroup.closure_le _).2 fun s hs => Subgroup.mem_centralizer_iff.2 fun t ht =>
      (Subgroup.mem_centralizer_iff.1 (h1 ht) s hs).symm
  exact (Subgroup.mem_centralizer_iff.1 (h2 hx) y hy).symm

end CFSG.ComponentClassification.CatLeafProof

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup

public theorem isPGroup_two_zpowers {M : Type*} [Group M] {x : M} (hx : x * x = 1) :
    IsPGroup 2 ↥(zpowers x) := by
  have h2 : x ^ 2 = 1 := by rw [pow_two]; exact hx
  rintro ⟨g, hg⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h2, one_zpow]

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.RankThree.PartTwo.Sec8.Hering611

public theorem _root_.CFSG.CGT.PushingUpLit.T2KSW.mem_normalizer_of_forall_conj_mem {M : Type*} [Group M] [Finite M] {D : Subgroup M} {w : M}
    (h : ∀ y ∈ D, w * y * w⁻¹ ∈ D) : w ∈ Subgroup.normalizer (D : Set M) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => h y hy, fun hy => ?_⟩
  let f : D → D := fun x => ⟨w * x * w⁻¹, h x x.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : w * (a : M) * w⁻¹ = w * (b : M) * w⁻¹ := congrArg Subtype.val hab
    exact Subtype.ext (by simpa using h1)
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) ⟨w * y * w⁻¹, hy⟩
  have h2 : w * (x : M) * w⁻¹ = w * y * w⁻¹ := congrArg Subtype.val hx
  have hxy : (x : M) = y := by simpa using h2
  rw [← hxy]
  exact x.2

end CFSG.RankThree.PartTwo.Sec8.Hering611

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_of_map_conj_eq {K : Subgroup G} {c : G}
    (h : K.map (MulAut.conj c).toMonoidHom = K) : c ∈ normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    rw [← h]
    exact ⟨y, hy, rfl⟩
  · intro hy
    rw [← h] at hy
    obtain ⟨k, hk, hky⟩ := hy
    have : k = y := by
      have := congrArg (fun t => c⁻¹ * t * c) hky
      simpa [MulAut.conj_apply, mul_assoc] using this
    rwa [this] at hk

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.EvenSmallLie.ThreeTransposition
open scoped Pointwise
variable {G : Type} [Group G]

public theorem mem_smul_sylow_iff {p : ℕ} (T : Sylow p G) (g x : G) :
    x ∈ (g • T : Sylow p G) ↔ g⁻¹ * x * g ∈ T := by
  rw [← SetLike.mem_coe, Sylow.coe_smul, Set.mem_smul_set_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end CFSG.EvenSmallLie.ThreeTransposition

namespace CFSG.LocalAnalysis.SteinbergBV.ConstantRank
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem le_normalizer_inf {S H K : Subgroup G} (hH : S ≤ normalizer (H : Set G))
    (hK : S ≤ normalizer (K : Set G)) : S ≤ normalizer ((H ⊓ K : Subgroup G) : Set G) := by
  intro s hs
  rw [mem_normalizer_iff]
  intro y
  rw [mem_inf, mem_inf, mem_normalizer_iff.1 (hH hs) y, mem_normalizer_iff.1 (hK hs) y]

end CFSG.LocalAnalysis.SteinbergBV.ConstantRank

namespace CFSG.Quasithin.SteinbergCD
open CFSG
open Subgroup
open scoped Pointwise

public theorem odd_card_center_of_pCore_eq_bot {Q : Type*} [Group Q] [Finite Q]
    (h : CFSG.pCore 2 Q = ⊥) : Odd (Nat.card (center Q)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center Q) 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne))
  have hz' : orderOf (z : Q) = 2 := by rw [Subgroup.orderOf_coe, hz]
  have hn : (zpowers (z : Q)).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
    have hc : Commute g (z : Q) := mem_center_iff.mp z.2 g
    rw [(hc.zpow_right k).eq, mul_inv_cancel_right]
    exact zpow_mem (mem_zpowers _) k⟩
  have hp : IsPGroup 2 (zpowers (z : Q)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz', pow_one])
  have hle : zpowers (z : Q) ≤ CFSG.pCore 2 Q := le_sSup ⟨hn, hp⟩
  rw [h] at hle
  have h1 : (z : Q) = 1 := (mem_bot).mp (hle (mem_zpowers _))
  rw [h1, orderOf_one] at hz'
  norm_num at hz'

end CFSG.Quasithin.SteinbergCD

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.L29E

public theorem le_pCore_of_normal {X : Type*} [Group X] (p : ℕ) (S : Subgroup X) [S.Normal]
    (hS : IsPGroup p ↥S) : S ≤ pCore p X :=
  le_sSup ⟨inferInstance, hS⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.L29E

namespace CFSG.GH74.GLS.C3.Layer1.Thm1
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem orderOf_conj_eq {z : G} (g : G) : orderOf (g * z * g⁻¹) = orderOf z := by
  have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
  simpa [MulAut.conj_apply] using this

end CFSG.GH74.GLS.C3.Layer1.Thm1

namespace CFSG.QuasithinUnique.SteinbergBQ.RankOneSplit

public theorem commute_closure {G : Type*} [Group G] {S T : Set G}
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b = b * a) {a b : G} (ha : a ∈ Subgroup.closure S)
    (hb : b ∈ Subgroup.closure T) : a * b = b * a := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure T : Set G) := by
    rw [Subgroup.closure_le]
    intro a ha
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro b hb
    have h2 : Subgroup.closure T ≤ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.closure_le]
      intro b hb
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (h a ha b hb).symm
    exact Subgroup.mem_centralizer_singleton_iff.1 (h2 hb)
  exact (Subgroup.mem_centralizer_iff.1 (h1 ha) b hb).symm

end CFSG.QuasithinUnique.SteinbergBQ.RankOneSplit

namespace CFSG.LargeExtraspecial.DW.Sm77
open Subgroup
variable {G : Type*} [Group G]

public theorem conj_mem_map_conj {H : Subgroup G} (g : G) {h : G} (hh : h ∈ H) :
    g * h * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom :=
  ⟨h, hh, rfl⟩

end CFSG.LargeExtraspecial.DW.Sm77

namespace CFSG

public theorem _root_.CFSG.GroupTheory.isPGroup_zpowers_of_sq_eq_one {G : Type*} [Group G] {a : G} (h : a ^ 2 = 1) :
    IsPGroup 2 (Subgroup.zpowers a) := by
  have hd : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one h
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h1]; rfl)
  · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h2]; rfl)

end CFSG

namespace CFSG.AGLEmbeddingD2
variable {G : Type*} [Group G]

public theorem normalizer_map_conj (g : G) (Y : Subgroup G) :
    Subgroup.normalizer ((Y.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (Y : Set G)).map (MulAut.conj g).toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq Y (MulAut.conj g)).symm

end CFSG.AGLEmbeddingD2
