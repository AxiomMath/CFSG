module

public import Mathlib
public import CFSG.Open.Defs

public section

namespace CFSG.Open

open Finset

@[expose] def orderA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), (q ^ i - 1)) / Nat.gcd (n + 1) (q - 1)

@[expose] def orderTwistedA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), if Even i then q ^ i - 1 else q ^ i + 1) /
    Nat.gcd (n + 1) (q + 1)

@[expose] def orderBC (n q : ℕ) : ℕ :=
  q ^ (n * n) * (∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1)) / Nat.gcd 2 (q - 1)

@[expose] def orderD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n - 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n - 1)

@[expose] def orderTwistedD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n + 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n + 1)

@[expose] def orderE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q - 1)

@[expose] def orderTwistedE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q + 1)

@[expose] def orderE7 (q : ℕ) : ℕ :=
  q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
    (q ^ 2 - 1) / Nat.gcd 2 (q - 1)

@[expose] def orderE8 (q : ℕ) : ℕ :=
  q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
    (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)

@[expose] def orderF4 (q : ℕ) : ℕ :=
  q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def orderG2 (q : ℕ) : ℕ :=
  q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def orderTrialityD4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def orderSuzuki (q : ℕ) : ℕ :=
  q ^ 2 * (q ^ 2 + 1) * (q - 1)

@[expose] def orderRee (q : ℕ) : ℕ :=
  q ^ 3 * (q ^ 3 + 1) * (q - 1)

@[expose] def orderTwistedF4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)

@[expose] def orderTits : ℕ := 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13

set_option maxHeartbeats 800000 in
@[expose] def sporadicOrders : Finset ℕ :=
  { 2 ^ 4 * 3 ^ 2 * 5 * 11,
    2 ^ 6 * 3 ^ 3 * 5 * 11,
    2 ^ 7 * 3 ^ 2 * 5 * 7 * 11,
    2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23,
    2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23,
    2 ^ 3 * 3 * 5 * 7 * 11 * 19,
    2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7,
    2 ^ 7 * 3 ^ 5 * 5 * 17 * 19,
    2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43,
    2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11,
    2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11,
    2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17,
    2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29,
    2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13,
    2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31,
    2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23,
    2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23,
    2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23,
    2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13,
    2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23,
    2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29,
    2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19,
    2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67,
    2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31,
    2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,
    2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
      59 * 71 }

@[expose] def cfsgOrders : Set ℕ :=
  {m | m.Prime} ∪
  {m | ∃ n : ℕ, 5 ≤ n ∧ m = Nat.factorial n / 2} ∪
  {m | ∃ n q : ℕ, 1 ≤ n ∧ IsPrimePow q ∧ m = orderA n q} ∪
  {m | ∃ n q : ℕ, 2 ≤ n ∧ IsPrimePow q ∧ m = orderTwistedA n q} ∪
  {m | ∃ n q : ℕ, 2 ≤ n ∧ IsPrimePow q ∧ m = orderBC n q} ∪
  {m | ∃ n q : ℕ, 4 ≤ n ∧ IsPrimePow q ∧ m = orderD n q} ∪
  {m | ∃ n q : ℕ, 4 ≤ n ∧ IsPrimePow q ∧ m = orderTwistedD n q} ∪
  {m | ∃ q : ℕ, IsPrimePow q ∧
    (m = orderE6 q ∨ m = orderTwistedE6 q ∨ m = orderE7 q ∨ m = orderE8 q ∨
      m = orderF4 q ∨ m = orderG2 q ∨ m = orderTrialityD4 q)} ∪
  {m | ∃ k : ℕ, 1 ≤ k ∧
    (m = orderSuzuki (2 ^ (2 * k + 1)) ∨ m = orderTwistedF4 (2 ^ (2 * k + 1)))} ∪
  {m | ∃ k : ℕ, 1 ≤ k ∧ m = orderRee (3 ^ (2 * k + 1))} ∪
  {orderTits} ∪
  (sporadicOrders : Set ℕ)

@[expose] def IsKProperByOrder (G : Type*) [Group G] : Prop :=
  ∀ (K L : Subgroup G), K ≠ ⊤ → L ≤ K → ∀ [(L.subgroupOf K).Normal],
    IsSimpleGroup (K ⧸ L.subgroupOf K) →
    (∃ a b : K ⧸ L.subgroupOf K, a * b ≠ b * a) →
    Nat.card (K ⧸ L.subgroupOf K) ∈ knownSimpleOrders

@[expose] def componentClassificationOddCore (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ Odd (Nat.card N)}

instance componentClassificationOddCore_normal (H : Type*) [Group H] :
    (componentClassificationOddCore H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def componentClassificationComponentType (G : Type*) [Group G] : Prop :=
  ∃ t : G, orderOf t = 2 ∧
    ∃ L : Subgroup (Subgroup.centralizer ({t} : Set G) ⧸
        componentClassificationOddCore (Subgroup.centralizer ({t} : Set G))),
      IsComponentOf L ⊤

@[expose] def disconnectedInvolutionCommutingGraph (G : Type*) [Group G] :
    SimpleGraph {t : G // orderOf t = 2} :=
  SimpleGraph.fromRel fun t u => (t : G) * u = u * t

end CFSG.Open

end

namespace CFSG.LocalAnalysis.GLTheoremA.D4T
open CFSG.Open

public theorem orderG2_pow_dvd (q : ℕ) : q ^ 6 ∣ orderG2 q := by
  unfold orderG2; simp only [mul_assoc]; exact dvd_mul_right _ _

end CFSG.LocalAnalysis.GLTheoremA.D4T

namespace CFSG.LocalAnalysis.GLTheoremA.D4T
open CFSG.Open

public theorem orderF4_pow_dvd (q : ℕ) : q ^ 24 ∣ orderF4 q := by
  unfold orderF4; simp only [mul_assoc]; exact dvd_mul_right _ _

end CFSG.LocalAnalysis.GLTheoremA.D4T

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

public theorem sq_dvd_orderSuzuki (q : ℕ) : q ^ 2 ∣ CFSG.Open.orderSuzuki q := by
  unfold CFSG.Open.orderSuzuki
  exact Dvd.dvd.mul_right (Dvd.intro _ rfl) _

end CFSG.RankThree.PartTwo.Sec4.Ronan148L

namespace CFSG.LocalAnalysis.GLTheoremA.D4T
open CFSG.Open

public theorem orderE8_pow_dvd (q : ℕ) : q ^ 120 ∣ orderE8 q := by
  unfold orderE8; simp only [mul_assoc]; exact dvd_mul_right _ _

end CFSG.LocalAnalysis.GLTheoremA.D4T

namespace CFSG.LocalAnalysis.GLTheoremA.D4T
open CFSG.Open

public theorem orderTrialityD4_pow_dvd (q : ℕ) : q ^ 12 ∣ orderTrialityD4 q := by
  unfold orderTrialityD4; simp only [mul_assoc]; exact dvd_mul_right _ _

end CFSG.LocalAnalysis.GLTheoremA.D4T

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem i112b_orderA2
    {Q : ℕ} (hQ : Q % 3 = 1) :
    CFSG.Open.orderA 2 Q = Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) / 3 := by
  have hg : Nat.gcd 3 (Q - 1) = 3 := Nat.gcd_eq_left (by omega)
  have hprod : ∏ i ∈ Finset.Icc 2 3, (Q ^ i - 1) = (Q ^ 2 - 1) * (Q ^ 3 - 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} from by decide, Finset.prod_pair (by norm_num)]
  unfold CFSG.Open.orderA
  simp only [show 2 * (2 + 1) / 2 = 3 from rfl, show 2 + 1 = 3 from rfl, hg, hprod]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem i112b_orderTwistedA2
    {Q : ℕ} (hQ : Q % 3 = 2) :
    CFSG.Open.orderTwistedA 2 Q = Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 + 1)) / 3 := by
  have hg : Nat.gcd 3 (Q + 1) = 3 := Nat.gcd_eq_left (by omega)
  have hprod : ∏ i ∈ Finset.Icc 2 3, (if Even i then Q ^ i - 1 else Q ^ i + 1) =
      (Q ^ 2 - 1) * (Q ^ 3 + 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} from by decide, Finset.prod_pair (by norm_num),
      ite_eq_left (by decide), ite_eq_right (by decide)]
  unfold CFSG.Open.orderTwistedA
  simp only [show 2 * (2 + 1) / 2 = 3 from rfl, show 2 + 1 = 3 from rfl, hg, hprod]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.I137C3.Core3Arith
open CFSG.Open

public theorem orderA_two (q : ℕ) :
    orderA 2 q = q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)) / Nat.gcd 3 (q - 1) := by
  have h : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
  simp [orderA, h]

end CFSG.LocalAnalysis.GLTheoremA.I137C3.Core3Arith

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110m

public theorem not_three_dvd_orderSuzuki_d4cls (m : ℕ) :
    ¬ 3 ∣ CFSG.Open.orderSuzuki (2 ^ (2 * m + 1)) := by
  intro h
  have h1 : ((CFSG.Open.orderSuzuki (2 ^ (2 * m + 1)) : ℕ) : ZMod 3) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 3) 3 _).2 h
  have hq1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  have h2 : (2 : ZMod 3) ^ (2 * m + 1) = 2 := by
    rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  unfold CFSG.Open.orderSuzuki at h1
  push_cast [Nat.cast_sub hq1] at h1
  rw [h2] at h1
  exact absurd h1 (by decide)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110m

namespace CFSG.LocalAnalysis.GLTheoremA.S265
open CFSG.Open

public theorem ordTwistedA_eq (n Q : ℕ) (hQ : 1 ≤ Q) : ordTwistedA n Q = orderTwistedA n Q := by
  unfold ordTwistedA orderTwistedA
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : 1 ≤ Q ^ i := Nat.one_le_pow _ _ hQ
  have hc : ((Q ^ i : ℕ) : ℤ) = (Q : ℤ) ^ i := Nat.cast_pow Q i
  rcases Nat.even_or_odd i with hi | hi
  · rw [ite_eq_left hi, hi.neg_one_pow]
    omega
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hi), hi.neg_one_pow]
    omega

end CFSG.LocalAnalysis.GLTheoremA.S265

namespace CFSG.PreuniquenessRankFour.Helpers
universe u
open CFSG.Open

public theorem nonabelian_simple_isQuasisimple
    (source : Type u) [Group source] [IsSimpleGroup source]
    (hnonab : ∃ first second : source, first * second ≠ second * first) :
    IsQuasisimple source := by
  have hcommutator : commutator source = ⊤ := by
    rcases (inferInstance : (commutator source).Normal).eq_bot_or_eq_top with hbot | htop
    · have hcommutative := (commutator_eq_bot_iff source).mp hbot
      obtain ⟨first, second, hnotCommute⟩ := hnonab
      exact False.elim (hnotCommute ((isMulCommutative_iff.mp hcommutative) first second))
    · exact htop
  have hcenter : Subgroup.center source = ⊥ := by
    rcases (inferInstance : (Subgroup.center source).Normal).eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · have hcommutative := Subgroup.center_eq_top_iff.mp htop
      obtain ⟨first, second, hnotCommute⟩ := hnonab
      exact False.elim (hnotCommute ((isMulCommutative_iff.mp hcommutative) first second))
  refine ⟨hcommutator, ?_⟩
  let equivalence := (QuotientGroup.congr (Subgroup.center source) (⊥ : Subgroup source)
    (MulEquiv.refl source) (by simpa using hcenter)).trans QuotientGroup.quotientBot
  exact equivalence.isSimpleGroup

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open

public theorem orderA_two_ge_20160 {R : ℕ} (hR : 4 ≤ R) : 20160 ≤ orderA 2 R := by
  rw [I137C3.Core3Arith.orderA_two]
  set X := R ^ 3 * ((R ^ 2 - 1) * (R ^ 3 - 1)) with hX
  have hgpos : 0 < Nat.gcd 3 (R - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hgle : Nat.gcd 3 (R - 1) ≤ 3 := Nat.gcd_le_left _ (by norm_num)
  have hdiv : X / 3 ≤ X / Nat.gcd 3 (R - 1) := Nat.div_le_div_left hgle hgpos
  have h1 : 64 ≤ R ^ 3 := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ R ^ 3 := Nat.pow_le_pow_left hR 3
  have h2 : 15 ≤ R ^ 2 - 1 := by
    have : 16 ≤ R ^ 2 := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ R ^ 2 := Nat.pow_le_pow_left hR 2
    omega
  have h3 : 63 ≤ R ^ 3 - 1 := by omega
  have hXlow : 60480 ≤ X := by
    calc 60480 = 64 * (15 * 63) := by norm_num
      _ ≤ R ^ 3 * ((R ^ 2 - 1) * (R ^ 3 - 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have hmain : 20160 ≤ X / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
    norm_num
    exact hXlow
  exact hmain.trans hdiv

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.AGLEmbedding.LeviBlock

public theorem orthMinus_not_isQuasisimple_of_comm {S : Type} [Group S] (h : ∀ x y : S, x * y = y * x) :
    ¬ CFSG.Open.IsQuasisimple S := by
  rintro ⟨-, hs⟩
  obtain ⟨a, b, hab⟩ := (IsSimpleGroup.toNontrivial (G := S ⧸ Subgroup.center S)).exists_pair_ne
  induction a using QuotientGroup.induction_on with | H x => ?_
  induction b using QuotientGroup.induction_on with | H y => ?_
  exact hab (QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun z => h z _))

end CFSG.AGLEmbedding.LeviBlock
