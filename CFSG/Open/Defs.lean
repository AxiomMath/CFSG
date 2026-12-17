module

public import Mathlib
public import CFSG.Open.Catalog
public import CFSG.Foundations.KCore
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

public section

namespace CFSG.Open

@[expose] def ordA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Finset.Icc 2 (n + 1), (q ^ i - 1)) / Nat.gcd (n + 1) (q - 1)

@[expose] def ordTwistedA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Finset.Icc 2 (n + 1), (q ^ i - (-1 : ℤ) ^ i).toNat) /
    Nat.gcd (n + 1) (q + 1)

@[expose] def ordBC (n q : ℕ) : ℕ :=
  q ^ (n * n) * (∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)) / Nat.gcd 2 (q - 1)

@[expose] def ordD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n - 1) * (∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n - 1)

@[expose] def ordTwistedD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n + 1) * (∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n + 1)

@[expose] def ordE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q - 1)

@[expose] def ordTwistedE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q + 1)

@[expose] def ordE7 (q : ℕ) : ℕ :=
  q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) *
    (q ^ 6 - 1) * (q ^ 2 - 1) / Nat.gcd 2 (q - 1)

@[expose] def ordE8 (q : ℕ) : ℕ :=
  q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
    (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)

@[expose] def ordF4 (q : ℕ) : ℕ :=
  q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def ordG2 (q : ℕ) : ℕ := q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def ordTrialityD4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

@[expose] def ordSuzuki (q : ℕ) : ℕ := q ^ 2 * (q ^ 2 + 1) * (q - 1)

@[expose] def ordRee (q : ℕ) : ℕ := q ^ 3 * (q ^ 3 + 1) * (q - 1)

@[expose] def ordTwistedF4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)

@[expose] def ordTits : ℕ := 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13

set_option maxHeartbeats 800000 in
@[expose] def sporadicOrderList : Finset ℕ :=
  { 2 ^ 4 * 3 ^ 2 * 5 * 11, 2 ^ 6 * 3 ^ 3 * 5 * 11, 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11,
    2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23, 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23, 2 ^ 3 * 3 * 5 * 7 * 11 * 19,
    2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7, 2 ^ 7 * 3 ^ 5 * 5 * 17 * 19,
    2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43, 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11,
    2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11, 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17,
    2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29, 2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13,
    2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31, 2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23,
    2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23, 2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23,
    2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13, 2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23,
    2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29, 2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19,
    2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67, 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31,
    2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,
    2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 *
      71 }

@[expose] def lieOrdersOver (q : ℕ) : Set ℕ :=
  {m | ∃ n, 1 ≤ n ∧ m = ordA n q} ∪ {m | ∃ n, 2 ≤ n ∧ m = ordTwistedA n q} ∪
  {m | ∃ n, 2 ≤ n ∧ m = ordBC n q} ∪ {m | ∃ n, 4 ≤ n ∧ m = ordD n q} ∪
  {m | ∃ n, 4 ≤ n ∧ m = ordTwistedD n q} ∪
  {ordE6 q, ordTwistedE6 q, ordE7 q, ordE8 q, ordF4 q, ordG2 q, ordTrialityD4 q}

@[expose] def lieOrdersChar (p : ℕ) : Set ℕ :=
  {m | ∃ k, 1 ≤ k ∧ m ∈ lieOrdersOver (p ^ k)} ∪
  {m | p = 2 ∧ ∃ k, 1 ≤ k ∧ (m = ordSuzuki (2 ^ (2 * k + 1)) ∨
    m = ordTwistedF4 (2 ^ (2 * k + 1)))} ∪
  {m | p = 3 ∧ ∃ k, 1 ≤ k ∧ m = ordRee (3 ^ (2 * k + 1))} ∪
  {m | p = 2 ∧ m = ordTits}

@[expose] def knownSimpleOrders : Set ℕ :=
  {m | m.Prime} ∪ {m | ∃ n, 5 ≤ n ∧ m = Nat.factorial n / 2} ∪
  {m | ∃ p, p.Prime ∧ m ∈ lieOrdersChar p} ∪ (sporadicOrderList : Set ℕ)

@[expose] def IsCatalogGroup (H : Type*) [Group H] : Prop :=
  ∃ i : TauCeti.CFSGIndex, Nonempty (H ≃* i.Group)

@[expose] def IsKGroup (X : Type*) [Group X] : Prop :=
  KCore.KGroupNonab @IsCatalogGroup X

@[expose] def IsKProper (G : Type*) [Group G] : Prop :=
  KCore.KProperNonab @IsCatalogGroup G

@[expose] def IsQuasisimple (G : Type*) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

inductive IsSubnormal {G : Type*} [Group G] : Subgroup G → Subgroup G → Prop
  | refl (H : Subgroup G) : IsSubnormal H H
  | step {H M K : Subgroup G} : H ≤ M → (H.subgroupOf M).Normal → IsSubnormal M K →
      IsSubnormal H K

@[expose] def IsComponentOf {G : Type*} [Group G] (L K : Subgroup G) : Prop :=
  L ≤ K ∧ IsSubnormal L K ∧ IsQuasisimple L

@[expose] def HasInvolutionComponent (G : Type*) [Group G] : Prop :=
  ∃ (t : G) (L : Subgroup G), t ≠ 1 ∧ t ^ 2 = 1 ∧
    IsComponentOf L (Subgroup.centralizer ({t} : Set G))

end CFSG.Open

end

namespace CFSG.Quasithin.H13.L1295B
open CFSG.Open

public theorem _root_.CFSG.Quasithin.GoldS146R.ordTwistedA_two_eq' (q : ℕ) (hq : 1 ≤ q) :
    ordTwistedA 2 q = q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) / Nat.gcd 3 (q + 1) := by
  have h1 : ((q : ℤ) ^ 2 - (-1) ^ 2).toNat = q ^ 2 - 1 := by
    rw [show ((q : ℤ) ^ 2 - (-1) ^ 2) = ((q ^ 2 - 1 : ℕ) : ℤ) by
      push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hq)]; ring]
    exact Int.toNat_natCast _
  have h2 : ((q : ℤ) ^ 3 - (-1) ^ 3).toNat = q ^ 3 + 1 := by
    rw [show ((q : ℤ) ^ 3 - (-1) ^ 3) = ((q ^ 3 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  unfold ordTwistedA
  rw [show Finset.Icc 2 (2 + 1) = {2, 3} by decide, Finset.prod_pair (by norm_num), h1, h2]

end CFSG.Quasithin.H13.L1295B

namespace CFSG.ClassicalGroups.Orthogonal.Small

public theorem _root_.CFSG.RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : CFSG.Open.IsQuasisimple G) : CFSG.Open.IsQuasisimple H := by
  obtain ⟨hperf, hsimple⟩ := hG
  refine ⟨?_, ?_⟩
  · have : commutator H = (commutator G).map e.toMonoidHom := by
      rw [commutator, commutator, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ e.surjective]
    rw [this, hperf, Subgroup.map_top_of_surjective _ e.surjective]
  · exact (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e
      (Subgroup.map_center_eq e)).symm.isSimpleGroup

end CFSG.ClassicalGroups.Orthogonal.Small

namespace CFSG.ComponentClassification.Quasisimple
open CFSG.Open

public theorem _root_.CFSG.LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple {G : Type*} [Group G]
    (hquasisimple : IsQuasisimple G) (subgroup : Subgroup G) [subgroup.Normal] :
    subgroup ≤ Subgroup.center G ∨ subgroup = ⊤ := by
  let quotient := QuotientGroup.mk' (Subgroup.center G)
  let : IsSimpleGroup (G ⧸ Subgroup.center G) := hquasisimple.2
  have hnormal : (subgroup.map quotient).Normal :=
    Subgroup.Normal.map inferInstance quotient (QuotientGroup.mk'_surjective _)
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · left
    have hkernel : subgroup ≤ quotient.ker := subgroup.map_eq_bot_iff.mp hbot
    change subgroup ≤ (QuotientGroup.mk' (Subgroup.center G)).ker at hkernel
    simpa only [QuotientGroup.ker_mk'] using hkernel
  · right
    have hsup : subgroup ⊔ Subgroup.center G = ⊤ := by
      have hcomap := Subgroup.comap_map_eq quotient subgroup
      rw [htop, Subgroup.comap_top, QuotientGroup.ker_mk'] at hcomap
      exact hcomap.symm
    have hderived : commutator G ≤ subgroup :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup
    rw [hquasisimple.1] at hderived
    exact top_unique hderived

end CFSG.ComponentClassification.Quasisimple

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem ne_bot_of_component {L : Subgroup Y} (hL : IsComponentOf L ⊤) : L ≠ ⊥ := by
  intro hbot
  have hs : IsSimpleGroup (↥L ⧸ Subgroup.center ↥L) := hL.2.2.2
  obtain ⟨a, b, hab⟩ := hs.toNontrivial.exists_pair_ne
  apply hab
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  have ha : (a' : Y) ∈ (⊥ : Subgroup Y) := hbot ▸ a'.2
  have hb : (b' : Y) ∈ (⊥ : Subgroup Y) := hbot ▸ b'.2
  have : a' = b' := Subtype.ext ((Subgroup.mem_bot.mp ha).trans (Subgroup.mem_bot.mp hb).symm)
  rw [this]

end CFSG.AGLEmbedding

namespace CFSG.ComponentClassification.AschbacherTheorem5.DeltaGlobal
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.b3Lie_isQuasisimple_of_simple {L : Type*} [Group L] [IsSimpleGroup L]
    (hna : ∃ a b : L, a * b ≠ b * a) : IsQuasisimple L := by
  obtain ⟨a, b, hab⟩ := hna
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator L) with hbot | htop
    · exfalso
      have hmem : ⁅a, b⁆ ∈ commutator L :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
      exact hab hmem
    · exact htop
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center L) with hbot | htop
    · exact ((QuotientGroup.quotientMulEquivOfEq hbot).trans
        QuotientGroup.quotientBot).isSimpleGroup
    · exfalso
      have hmem : a ∈ Subgroup.center L := htop ▸ Subgroup.mem_top a
      exact hab (Subgroup.mem_center_iff.mp hmem b).symm

end CFSG.ComponentClassification.AschbacherTheorem5.DeltaGlobal

namespace CFSG.LocalAnalysis.GLTheoremA.I142N

public theorem _root_.CFSG.CGT.Foote82.nontrivial_of_isQuasisimple_inh {Q : Type*} [Group Q] (hQ : CFSG.Open.IsQuasisimple Q) :
    Nontrivial Q := by
  obtain ⟨_, hs⟩ := hQ
  have := hs.toNontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Q ⧸ Subgroup.center Q)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨⟨a, b, fun h => hab (by rw [h])⟩⟩

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.StandardType.SCFourCover

public theorem _root_.CFSG.ClassicalInvolution.not_isSolvable_of_open_isQuasisimple {X : Type*} [Group X]
    (hX : CFSG.Open.IsQuasisimple X) : ¬ Group.IsSolvable X := by
  have := hX.2.toNontrivial
  have : Nontrivial X := (QuotientGroup.mk_surjective (s := Subgroup.center X)).nontrivial
  have : Group.IsPerfect X := ⟨hX.1⟩
  exact Group.IsPerfect.not_isSolvable X

end CFSG.StandardType.SCFourCover

namespace CFSG.LocalAnalysis.GLTheoremA.H1420

public theorem ne_bot_of_isComponentOf_top {Q : Type} [Group Q] {A : Subgroup Q}
    (h : CFSG.Open.IsComponentOf A ⊤) : A ≠ ⊥ := by
  rintro rfl
  have := h.2.2.2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (↥(⊥ : Subgroup Q) ⧸ Subgroup.center ↥(⊥ : Subgroup Q))
  apply hxy
  have hz : ∀ z : ↥(⊥ : Subgroup Q) ⧸ Subgroup.center ↥(⊥ : Subgroup Q), z = 1 := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    have ha : a = 1 := Subtype.ext (show (a : Q) = 1 from Subgroup.mem_bot.1 a.2)
    rw [ha]
    rfl
  exact (hz x).trans (hz y).symm

end CFSG.LocalAnalysis.GLTheoremA.H1420

namespace CFSG.GH74.Generic.BProg.B2.PumpupOutOrders
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.ordG2_le' (q : ℕ) : ordG2 q ≤ q ^ 14 := by
  unfold ordG2
  calc q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 6 * q ^ 6 * q ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = q ^ 14 := by ring

end CFSG.GH74.Generic.BProg.B2.PumpupOutOrders

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7G23
open CFSG.Open

public theorem ordA_one_odd (k : ℕ) : ordA 1 (2 * k + 1) = 2 * k * (k + 1) * (2 * k + 1) := by
  have h2 : (2 * k + 1) ^ 2 - 1 = 4 * k * (k + 1) := by
    have : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
    omega
  have h3 : Nat.gcd (1 + 1) (2 * k + 1 - 1) = 2 := by
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]
    simp
  have h4 : (∏ i ∈ Finset.Icc 2 (1 + 1), ((2 * k + 1) ^ i - 1)) = 4 * k * (k + 1) := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, Finset.Icc_self, Finset.prod_singleton, h2]
  have h5 : (2 * k + 1) ^ (1 * (1 + 1) / 2) = 2 * k + 1 := by norm_num
  simp only [ordA, h3, h4, h5]
  have : (2 * k + 1) * (4 * k * (k + 1)) = 2 * (2 * k * (k + 1) * (2 * k + 1)) := by ring
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7G23

namespace CFSG.OddStandard.SmallF3.HypA2
open CFSG.Open

public theorem ordA_one_mul_two {q : ℕ} (hq : Odd q) : ordA 1 q * 2 = q * (q ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := hq
  unfold ordA
  have hg : Nat.gcd (1 + 1) (2 * k + 1 - 1) = 2 := by
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    exact Nat.gcd_eq_left (dvd_mul_right 2 k)
  rw [show 1 * (1 + 1) / 2 = 1 by rfl, pow_one, show Finset.Icc 2 (1 + 1) = {2} by rfl,
    Finset.prod_singleton, hg]
  apply Nat.div_mul_cancel
  have h1 : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * (k + 1)) := by
    have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    omega
  rw [h1]
  exact Dvd.dvd.mul_left (dvd_mul_right 2 _) _

end CFSG.OddStandard.SmallF3.HypA2

namespace CFSG.GH74.GLS.Prop27

public theorem ordA_one_of_odd {q : ℕ} (hq : Odd q) :
    CFSG.Open.ordA 1 q = q * (q ^ 2 - 1) / 2 := by
  have h2 : 2 ∣ q - 1 := by
    obtain ⟨k, rfl⟩ := hq
    exact ⟨k, by omega⟩
  simp [CFSG.Open.ordA, Nat.gcd_eq_left h2]

end CFSG.GH74.GLS.Prop27

namespace CFSG.LargeExtraspecial.A2Mod.Ord
open CFSG.Open

public theorem ordTrialityD4_two : ordTrialityD4 2 = 211341312 := by decide

end CFSG.LargeExtraspecial.A2Mod.Ord

namespace CFSG.LocalAnalysis.GLTheoremA.H248

public theorem isoInvariant_isCatalogGroup : CFSG.KCore.IsoInvariant (@CFSG.Open.IsCatalogGroup) := by
  intro X Y _ _ e h
  obtain ⟨i, ⟨f⟩⟩ := h
  exact ⟨i, ⟨e.trans f⟩⟩

end CFSG.LocalAnalysis.GLTheoremA.H248

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TorusQS
open scoped MatrixGroups commutatorElement

public theorem _root_.CFSG.ASVolI.burnsideB46_w1g_isQuasisimple {G : Type*} [Group G] [IsSimpleGroup G]
    (hZ : Subgroup.center G = ⊥) : CFSG.Open.IsQuasisimple G := by
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := exists_pair_ne G
      have htop : Subgroup.center G = ⊤ := by
        rw [eq_top_iff]
        intro z _
        rw [Subgroup.mem_center_iff]
        intro g
        have hc : ⁅g, z⁆ ∈ commutator G := by
          rw [commutator_def]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top z)
        rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
        exact hc
      have hab' : a = b := by
        have ha : a ∈ Subgroup.center G := htop ▸ Subgroup.mem_top a
        have hb : b ∈ Subgroup.center G := htop ▸ Subgroup.mem_top b
        rw [hZ, Subgroup.mem_bot] at ha hb
        rw [ha, hb]
      exact hab hab'
    · exact h
  · exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).isSimpleGroup

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TorusQS

namespace CFSG.Quasithin.A3
open CFSG.Open
variable {G : Type*} [Group G]

public theorem subnormal_of_normal {H K : Subgroup G} (hle : H ≤ K) (hN : (H.subgroupOf K).Normal) :
    IsSubnormal H K :=
  IsSubnormal.step hle hN (IsSubnormal.refl K)

end CFSG.Quasithin.A3

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzBridgeAux
open CFSG.Open
open scoped commutatorElement

public theorem exists_noncomm_quot {K : Type} [Group K] (hq : CFSG.Open.IsQuasisimple K) :
    ∃ a b : K ⧸ Subgroup.center K, a * b ≠ b * a := by
  by_contra hall
  push Not at hall
  have h1 : commutator K ≤ Subgroup.center K := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [← QuotientGroup.eq_one_iff]
    have := map_commutatorElement (QuotientGroup.mk' (Subgroup.center K)) g₁ g₂
    change (QuotientGroup.mk ⁅g₁, g₂⁆ : K ⧸ Subgroup.center K) = _ at this
    rw [this]
    exact commutatorElement_eq_one_iff_mul_comm.2 (hall _ _)
  have hctop : Subgroup.center K = ⊤ := top_le_iff.1 (hq.1 ▸ h1)
  have := hq.2.toNontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : K ⧸ Subgroup.center K)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff g).2 (hctop ▸ Subgroup.mem_top g))

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzBridgeAux

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KOB
open Subgroup

end CFSG.LocalAnalysis.UniquenessCase.UC22.KOB

namespace CFSG.LieType.SemisimpleCentralizers.Held

end CFSG.LieType.SemisimpleCentralizers.Held

namespace CFSG.SeitzReduction.RankOne

public theorem isQuasisimple_and_center_eq_bot_of_isSimpleGroup {B : Type*} [Group B] [IsSimpleGroup B]
    (hna : ∃ a b : B, a * b ≠ b * a) :
    CFSG.Open.IsQuasisimple B ∧ Subgroup.center B = ⊥ := by
  obtain ⟨a, b, hab⟩ := hna
  have hZ : Subgroup.center B = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center B) with h | h
    · exact h
    · exact absurd (Subgroup.mem_center_iff.mp (by rw [h]; exact Subgroup.mem_top b) a) hab
  have hP : commutator B = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator B) with h | h
    · refine absurd ?_ hab
      rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← h, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    · exact h
  let e : B ⧸ Subgroup.center B ≃* B :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  exact ⟨⟨hP, e.isSimpleGroup⟩, hZ⟩

end CFSG.SeitzReduction.RankOne

namespace CFSG.GH74.Generic.S3.L3Ord
open CFSG.Open

public theorem _root_.CFSG.ComponentClassification.GSThmB.Cov.ordA_one_formula (q : ℕ) : ordA 1 q = q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1) := by
  unfold ordA
  rw [show 1 * (1 + 1) / 2 = 1 by rfl, show Finset.Icc 2 (1 + 1) = {2} by rfl,
    Finset.prod_singleton, pow_one]

end CFSG.GH74.Generic.S3.L3Ord

namespace CFSG.ComponentClassification.CatFactsL4U4

public theorem two_mul_ordA_one {Q : ℕ} (hQ : Odd Q) : 2 * Open.ordA 1 Q = Q * (Q ^ 2 - 1) := by
  obtain ⟨t, rfl⟩ := hQ
  have hg : Nat.gcd 2 (2 * t + 1 - 1) = 2 := by
    rw [Nat.add_sub_cancel]
    exact Nat.gcd_eq_left (dvd_mul_right 2 t)
  have hdvd : 2 ∣ (2 * t + 1) * ((2 * t + 1) ^ 2 - 1) := by
    refine Dvd.dvd.mul_left ⟨2 * t ^ 2 + 2 * t, ?_⟩ _
    rw [show (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 by ring, Nat.add_sub_cancel]
    ring
  unfold Open.ordA
  rw [hg, show 1 * (1 + 1) / 2 = 1 by rfl, pow_one, show Finset.Icc 2 (1 + 1) = {2} by rfl,
    Finset.prod_singleton]
  exact Nat.mul_div_cancel' hdvd

end CFSG.ComponentClassification.CatFactsL4U4

namespace CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree

public theorem isCatalogGroup_transport {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (hB : CFSG.Open.IsCatalogGroup B) : CFSG.Open.IsCatalogGroup A := by
  obtain ⟨i, ⟨f⟩⟩ := hB
  exact ⟨i, ⟨e.trans f⟩⟩

end CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree

namespace CFSG.StandardType.TableCRes
open CFSG.Open

public theorem notAbel_of_comp {G : Type*} [Group G] {J K : Subgroup G} (hJ : IsComponentOf J K)
    (h : ∀ y ∈ J, ∀ z ∈ J, y * z = z * y) : False := by
  obtain ⟨-, -, -, hsimp⟩ := hJ
  have := hsimp
  have hc : Subgroup.center ↥J = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (h y y.2 x x.2)
  have : Subsingleton (↥J ⧸ Subgroup.center ↥J) := by
    rw [hc]
    exact QuotientGroup.subsingleton_quotient_top
  exact not_subsingleton (↥J ⧸ Subgroup.center ↥J) inferInstance

end CFSG.StandardType.TableCRes

namespace CFSG.RankThree.PartOne.FLM
open CFSG.Open

public theorem ordA_two_two : ordA 2 (2 ^ 2) = 20160 := by decide

end CFSG.RankThree.PartOne.FLM

namespace CFSG.HardMathSupport.Solomon.Coordinator

public theorem false_of_quasisimple_of_solvable {Y : Type*} [Group Y] (hq : CFSG.Open.IsQuasisimple Y)
    (hs : Group.IsSolvable Y) : False := by
  have : Group.IsPerfect Y := (Group.isPerfect_def (G := Y)).2 hq.1
  have : Nontrivial Y := by
    have := hq.2.toNontrivial
    exact (QuotientGroup.mk'_surjective (Subgroup.center Y)).nontrivial
  exact Group.IsPerfect.not_isSolvable Y hs

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.Open
open scoped Pointwise

public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3T.normal_le_center_or_eq_top_qs {H : Type*} [Group H] (hH : Open.IsQuasisimple H)
    {N : Subgroup H} (hN : N.Normal) : N ≤ center H ∨ N = ⊤ := by
  obtain ⟨hp, hs⟩ := hH
  have := hN.map (QuotientGroup.mk' (center H)) (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map (QuotientGroup.mk' (center H))) with
    h | h
  · left
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  · right
    have hsup : N ⊔ center H = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (center H)) N
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hZ : ⁅center H, center H⁆ = ⊥ :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Subgroup.center_le_centralizer _)
    have hmap : (⊤ : Subgroup H).map (QuotientGroup.mk' N) =
        (center H).map (QuotientGroup.mk' N) := by
      rw [← hsup, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
    have hcomm : commutator H ≤ N := by
      rw [_root_.commutator_def, ← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff,
        Subgroup.map_commutator, hmap, ← Subgroup.map_commutator, hZ, Subgroup.map_bot]
    exact eq_top_iff.mpr (hp ▸ hcomm)

end CFSG.ComponentClassification.AS81

namespace CFSG.StandardType.SporadicShape

public theorem lr2os_pow_dvd_ordTwistedF4 (q : ℕ) : q ^ 12 ∣ CFSG.Open.ordTwistedF4 q := by
  unfold CFSG.Open.ordTwistedF4
  simp only [mul_assoc]
  exact dvd_mul_right _ _

end CFSG.StandardType.SporadicShape

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139

public theorem quasisimple_normal {H : Type*} [Group H] (hQ : CFSG.Open.IsQuasisimple H) {N : Subgroup H}
    (hN : N.Normal) : N = ⊤ ∨ N ≤ Subgroup.center H := by
  obtain ⟨hp, hs⟩ := hQ
  have : IsSimpleGroup (H ⧸ Subgroup.center H) := hs
  have := hN.map (QuotientGroup.mk' (Subgroup.center H)) (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map (QuotientGroup.mk' (Subgroup.center H)))
    with h | h
  · right
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  · left
    have hsup : N ⊔ Subgroup.center H = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center H)) N
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hZ : ⁅Subgroup.center H, Subgroup.center H⁆ = ⊥ :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Subgroup.center_le_centralizer _)
    have hmap : (⊤ : Subgroup H).map (QuotientGroup.mk' N) =
        (Subgroup.center H).map (QuotientGroup.mk' N) := by
      rw [← hsup, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
    have hcomm : commutator H ≤ N := by
      rw [_root_.commutator_def, ← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff,
        Subgroup.map_commutator, hmap, ← Subgroup.map_commutator, hZ, Subgroup.map_bot]
    exact eq_top_iff.mpr (hp ▸ hcomm)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139

namespace CFSG.CGT.T75D
open CFSG.Open
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.b3Lie_exists_noncomm_of_isQuasisimple (hX : IsQuasisimple X) : ∃ a b : X, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have h1 := hX.2
  have : Nontrivial (X ⧸ Subgroup.center X) := h1.toNontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (X ⧸ Subgroup.center X)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [QuotientGroup.eq]
  exact Subgroup.mem_center_iff.2 fun g => hcon g _

end CFSG.CGT.T75D

namespace CFSG.LocalAnalysis.RankThreeTheoremC.LnTwoLift

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22br4_isQuasisimple_of_surjective {E Q : Type*} [Group E] [Group Q]
    (hE : CFSG.Open.IsQuasisimple E) (f : E →* Q) (hf : Function.Surjective f) [Nontrivial Q] :
    CFSG.Open.IsQuasisimple Q := by
  have : Group.IsPerfect E := ⟨hE.1⟩
  have : IsSimpleGroup (E ⧸ Subgroup.center E) := hE.2
  have hperf : Group.IsPerfect Q := Group.IsPerfect.ofSurjective hf
  have hcenter : ∀ z ∈ Subgroup.center E, f z ∈ Subgroup.center Q := by
    intro z hz
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    obtain ⟨e, rfl⟩ := hf g
    rw [← map_mul, ← map_mul, hz e]
  let g : E ⧸ Subgroup.center E →* Q ⧸ Subgroup.center Q :=
    QuotientGroup.map _ _ f (fun z hz => hcenter z hz)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Q) y
    obtain ⟨e, rfl⟩ := hf q
    exact ⟨QuotientGroup.mk' (Subgroup.center E) e, rfl⟩
  have hnt : Nontrivial (Q ⧸ Subgroup.center Q) := by
    by_contra hne
    rw [not_nontrivial_iff_subsingleton] at hne
    have hcomm : ∀ x : Q, x ∈ Subgroup.center Q := fun x => by
      have : (QuotientGroup.mk x : Q ⧸ Subgroup.center Q) = 1 := Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff x).1 this
    have hle : commutator Q ≤ ⊥ := by
      refine Subgroup.commutator_le.2 fun x _ y _ => ?_
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.1 (hcomm y) x
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    have hx' : x ∈ commutator Q := by rw [hperf.commutator_eq_top]; exact Subgroup.mem_top x
    exact hx (Subgroup.mem_bot.1 (hle hx'))
  exact ⟨hperf.commutator_eq_top, IsSimpleGroup.isSimpleGroup_of_surjective g hg⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.LnTwoLift

namespace CFSG.AGLEmbedding.OutElemRank

public theorem isPerfect_of_quasisimple {G : Type*} [Group G] (h : CFSG.Open.IsQuasisimple G) :
    Group.IsPerfect G :=
  ⟨h.1⟩

end CFSG.AGLEmbedding.OutElemRank

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K7145Proof

public theorem quotient_center_nonabelian {G : Type*} [Group G] (hq : CFSG.Open.IsQuasisimple G) :
    ∃ a b : G ⧸ Subgroup.center G, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsSimpleGroup (G ⧸ Subgroup.center G) := hq.2
  have hmap := Subgroup.map_commutator (⊤ : Subgroup G) ⊤ (QuotientGroup.mk' (Subgroup.center G))
  have hcomm : (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) = ⊤ := hq.1
  rw [hcomm, Subgroup.map_top, QuotientGroup.range_mk'] at hmap
  have hbot : (⁅(⊤ : Subgroup (G ⧸ Subgroup.center G)), ⊤⁆ :
      Subgroup (G ⧸ Subgroup.center G)) = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _
    rw [Subgroup.mem_centralizer_iff]
    intro b _
    exact hcon b a
  rw [hbot] at hmap
  exact top_ne_bot hmap

end CFSG.LocalAnalysis.RankThreeUC.S15.K7145Proof

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Ident

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k891a94contra_normal_dichotomy {Q : Type} [Group Q]
    (hQ : CFSG.Open.IsQuasisimple Q) {N : Subgroup Q} (hN : N.Normal) :
    N = ⊤ ∨ N ≤ Subgroup.center Q := by
  obtain ⟨hp, hs⟩ := hQ
  have := hN.map (QuotientGroup.mk' (Subgroup.center Q)) (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (N.map (QuotientGroup.mk' (Subgroup.center Q))) with h | h
  · right
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  · left
    have hsup : N ⊔ Subgroup.center Q = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center Q)) N
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hcomm : commutator Q ≤ N :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup
    exact eq_top_iff.mpr (hp ▸ hcomm)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Ident

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open

public theorem rtd_isSubnormal_top {T : Type} [Group T] [IsSimpleGroup T] {H K : Subgroup T}
    (h : IsSubnormal H K) : K = ⊤ → H = ⊥ ∨ H = ⊤ := by
  induction h with
  | refl H => intro hK; exact Or.inr hK
  | @step H M K hle hn _ ih =>
    intro hK
    rcases ih hK with hM | hM
    · exact Or.inl (le_bot_iff.1 (hM ▸ hle))
    · subst hM
      have : H.Normal :=
        ⟨fun n hn' g => (Subgroup.normal_subgroupOf_iff le_top).1 hn n g hn' (Subgroup.mem_top g)⟩
      exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isSubnormal_exists_normal {K A : Subgroup G} (h : IsSubnormal K A) (hne : K ≠ A) :
    ∃ M : Subgroup G, K ≤ M ∧ M ≤ A ∧ M ≠ A ∧ (M.subgroupOf A).Normal ∧ IsSubnormal K M := by
  induction h with
  | refl => exact absurd rfl hne
  | @step H M₁ A' hHM hn hM₁ ih =>
    by_cases hM : M₁ = A'
    · subst hM
      exact ⟨H, le_rfl, hHM, hne, hn, IsSubnormal.refl H⟩
    · obtain ⟨M₂, h1, h2, h3, h4, h5⟩ := ih hM
      exact ⟨M₂, hHM.trans h1, h2, h3, h4, IsSubnormal.step hHM hn h5⟩

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem k2_not_forall_comm_of_isQuasisimple {A : Type} [Group A] [Finite A]
    (hA : CFSG.Open.IsQuasisimple A) : ¬ ∀ a b : A, a * b = b * a := by
  rintro hc
  obtain ⟨-, hsimple⟩ := hA
  have := hsimple
  have hcenter : Subgroup.center A = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [Subgroup.mem_center_iff]
    intro y
    exact (hc z y).symm
  have : Subsingleton (A ⧸ Subgroup.center A) := QuotientGroup.subsingleton_iff.mpr hcenter
  obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial (A ⧸ Subgroup.center A)).exists_pair_ne
  exact hab (Subsingleton.elim a b)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
open Subgroup
open CFSG.Open
open scoped commutatorElement

public theorem isQuasisimple_of_equiv_alt8 {A : Type*} [Group A]
    (e : A ≃* alternatingGroup (Fin 8)) : IsQuasisimple A := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by norm_num)
  have hsA : IsSimpleGroup A := e.isSimpleGroup
  have hc : Subgroup.center (alternatingGroup (Fin 8)) = ⊥ :=
    alternatingGroup.center_eq_bot (by norm_num)
  have hcA : Subgroup.center A = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center A) with h | h
    · exact h
    · exfalso
      have hcomm : ∀ a b : A, a * b = b * a := fun a b =>
        (mem_center_iff.1 (h ▸ mem_top b) a)
      have : (⊤ : Subgroup (alternatingGroup (Fin 8))) ≤
          Subgroup.center (alternatingGroup (Fin 8)) := by
        intro x _
        rw [mem_center_iff]
        intro g
        apply e.symm.injective
        simpa using (hcomm (e.symm g) (e.symm x))
      rw [hc, top_le_iff] at this
      have hnt8 : Nontrivial (alternatingGroup (Fin 8)) := hs.toNontrivial
      exact bot_ne_top this
  have hnt : Nontrivial A := hsA.toNontrivial
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator A) with h | h
    · exfalso
      have htop : (⊤ : Subgroup A) ≤ Subgroup.centralizer ((⊤ : Subgroup A) : Set A) := by
        rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
        exact h
      rw [Subgroup.coe_top, Subgroup.centralizer_univ, hcA, top_le_iff] at htop
      exact bot_ne_top htop
    · exact h
  · exact ((QuotientGroup.quotientMulEquivOfEq hcA).trans QuotientGroup.quotientBot).isSimpleGroup

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

namespace CFSG.EvenSporadicStandard.Solomon78
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma43Rest.b1_isQuasisimple_of_simple {L : Type*} [Group L] (hs : IsSimpleGroup L)
    (hnc : ∃ a b : L, a * b ≠ b * a) : CFSG.Open.IsQuasisimple L := by
  have hZ : Subgroup.center L = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center L) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      exact hab ((Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b)) a)
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator L) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      have : ⁅a, b⁆ = 1 := by
        rw [← Subgroup.mem_bot, ← h]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact hab (commutatorElement_eq_one_iff_mul_comm.mp this)
    · exact h
  · let e : L ⧸ Subgroup.center L ≃* L :=
      (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
    exact @MulEquiv.isSimpleGroup _ _ _ _ hs e

end CFSG.EvenSporadicStandard.Solomon78

namespace CFSG.PreuniquenessRankFour.Helpers
universe u
open CFSG.Open

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.LocalAnalysis.GLTheoremA.S265F3

public theorem not_comm_of_quasisimple {Q : Type} [Group Q] (hq : CFSG.Open.IsQuasisimple Q) :
    ¬ IsMulCommutative Q := by
  intro hc
  have hle : commutator Q ≤ ⊥ := by
    show ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (IsMulCommutative.is_comm.comm a b)
  have htop : commutator Q = ⊤ := hq.1
  have hsub : Subsingleton (Q ⧸ Subgroup.center Q) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hx : x ∈ commutator Q := by rw [htop]; exact Subgroup.mem_top x
    have hy : y ∈ commutator Q := by rw [htop]; exact Subgroup.mem_top y
    have hx' := hle hx
    have hy' := hle hy
    rw [Subgroup.mem_bot] at hx' hy'
    rw [hx', hy']
  have := hq.2
  exact (not_subsingleton (Q ⧸ Subgroup.center Q)) hsub

end CFSG.LocalAnalysis.GLTheoremA.S265F3

namespace CFSG.RankThree.PartOne.FLM
open CFSG.Open

public theorem ordTwistedA_two_four : ordTwistedA 2 (2 ^ 2) = 62400 := by decide

end CFSG.RankThree.PartOne.FLM

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1314

public theorem openQuasi_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (hX : CFSG.Open.IsQuasisimple X) : CFSG.Open.IsQuasisimple Y := by
  obtain ⟨hc, hs⟩ := hX
  have hcen : (Subgroup.center X).map (e : X →* Y) = Subgroup.center Y := Subgroup.map_center_eq e
  refine ⟨?_, (MulEquiv.isSimpleGroup_congr (QuotientGroup.congr _ _ e hcen)).mp hs⟩
  rw [_root_.commutator_def] at hc ⊢
  rw [← Subgroup.map_top_of_surjective (e : X →* Y) e.surjective, ← Subgroup.map_commutator, hc]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1314

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Lin

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.isSubnormal_top_of_normal' {G : Type*} [Group G] {E : Subgroup G} (hE : E.Normal) :
    CFSG.Open.IsSubnormal E ⊤ :=
  CFSG.Open.IsSubnormal.step le_top (hE.subgroupOf ⊤) (CFSG.Open.IsSubnormal.refl ⊤)

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Lin

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Open

public theorem three_dvd_ordE6 {q : ℕ} (hq : ¬ 3 ∣ q) : 3 ∣ ordE6 q := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => hq (h ▸ dvd_zero 3)
  have h2 : 3 ∣ q ^ 2 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq1), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero]
    have h0 : ((q : ℕ) : ZMod 3) ≠ 0 := fun h => hq ((ZMod.natCast_eq_zero_iff q 3).1 h)
    generalize ((q : ℕ) : ZMod 3) = z at h0 ⊢
    revert z
    decide
  have h6 : 3 ∣ q ^ 6 - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 3
    rw [one_pow, ← pow_mul] at h
    exact h2.trans h
  have hnum : 9 ∣ q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) *
      (q ^ 2 - 1) := by
    have h9 : (9 : ℕ) = 3 * 3 := by norm_num
    rw [h9]
    exact Nat.mul_dvd_mul (Dvd.dvd.mul_right (Dvd.dvd.mul_left h6 _) _) h2
  have hg : Nat.gcd 3 (q - 1) = 1 ∨ Nat.gcd 3 (q - 1) = 3 :=
    (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three) _ (Nat.gcd_dvd_left 3 (q - 1))
  unfold ordE6
  obtain ⟨m, hm⟩ := hnum
  rw [hm]
  rcases hg with h | h
  · rw [h, Nat.div_one]
    exact Dvd.intro (3 * m) (by ring)
  · rw [h, show 9 * m = 3 * (3 * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    exact Dvd.intro m rfl

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I291Zero

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I291Zero

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.not_forall_comm_of_quasisimple {X : Type*} [Group X] (h : CFSG.Open.IsQuasisimple X)
    (hc : ∀ a b : X, a * b = b * a) : False := by
  have := h.2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X ⧸ Subgroup.center X)
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  apply hxy
  rw [QuotientGroup.eq, Subgroup.mem_center_iff]
  intro g
  exact hc _ _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.EvenSporadicStandard.Induction
open CFSG.Open

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecB.ordA_two_eq_formula (Q : ℕ) : ordA 2 Q = Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) / Nat.gcd 3 (Q - 1) := by
  unfold ordA
  have : ∏ i ∈ Finset.Icc 2 3, (Q ^ i - 1) = (Q ^ 2 - 1) * (Q ^ 3 - 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide]
    simp
  simp [this]

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.MinPar

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.ComponentBalance.center_quotient_eq_bot_of_quasisimple {G : Type*} [Group G] (hG : Open.IsQuasisimple G) :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  have := hG.2
  have : (Subgroup.center (G ⧸ Subgroup.center G)).Normal := inferInstance
  rcases hG.2.eq_bot_or_eq_top_of_normal (Subgroup.center (G ⧸ Subgroup.center G)) with h | h
  · exact h
  · exfalso
    have hker : commutator G ≤ (QuotientGroup.mk' (Subgroup.center G)).ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      have hc : QuotientGroup.mk' (Subgroup.center G) y ∈ Subgroup.center (G ⧸ Subgroup.center G) := by
        rw [h]; exact Subgroup.mem_top _
      rw [commutatorElement_def, mul_inv_eq_one]
      exact mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_center_iff.1 hc _)
    have htop : (QuotientGroup.mk' (Subgroup.center G)).ker = ⊤ := by
      rw [eq_top_iff, ← hG.1]; exact hker
    have := hG.2.toNontrivial
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
    obtain ⟨a₀, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b₀, rfl⟩ := QuotientGroup.mk_surjective b
    have ha : (QuotientGroup.mk' (Subgroup.center G)) a₀ = 1 :=
      MonoidHom.mem_ker.1 (htop ▸ Subgroup.mem_top _)
    have hb : (QuotientGroup.mk' (Subgroup.center G)) b₀ = 1 :=
      MonoidHom.mem_ker.1 (htop ▸ Subgroup.mem_top _)
    exact hab (ha.trans hb.symm)

end CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.MinPar

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_not_quasisimple_of_card_dvd_prime {X : Type*} [Group X] {p : ℕ}
    (hp : p.Prime) (h : Nat.card X ∣ p) : ¬ CFSG.Open.IsQuasisimple X := by
  intro hq
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic X := isCyclic_of_card_dvd_prime h
  have hsub : Subsingleton (X ⧸ Subgroup.center X) :=
    QuotientGroup.subsingleton_iff.mpr Subgroup.center_eq_top
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hq.2
  exact not_nontrivial_iff_subsingleton.mpr hsub inferInstance

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12a2
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.y10xB_isSubnormal_of_normal_in {V K : Subgroup G} (hVK : V ≤ K) (hV : (V.subgroupOf K).Normal) :
    IsSubnormal V K :=
  IsSubnormal.step hVK hV (IsSubnormal.refl K)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12a2

namespace CFSG.RankThree.PartTwo.Sec11.KSListsProof
open CFSG.Open (ordTrialityD4 ordG2)

public theorem ordG2_lt_pow {q : ℕ} (hq : 2 ≤ q) : ordG2 q < q ^ 14 := by
  unfold ordG2
  have h6 : q ^ 6 - 1 < q ^ 6 := Nat.sub_lt (by positivity) one_pos
  have h2 : q ^ 2 - 1 < q ^ 2 := Nat.sub_lt (by positivity) one_pos
  calc q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) = q ^ 6 * ((q ^ 6 - 1) * (q ^ 2 - 1)) := by ring
    _ < q ^ 6 * (q ^ 6 * q ^ 2) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' h6 h2) (by positivity)
    _ = q ^ 14 := by ring

end CFSG.RankThree.PartTwo.Sec11.KSListsProof

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen
open Equiv
open Equiv.Perm
open Subgroup
open CFSG.Open

public theorem isQuasisimple_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    CFSG.Open.IsQuasisimple (alternatingGroup (Fin n)) := by
  have hcard : 5 ≤ Nat.card (Fin n) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn
  have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hcard
  have hc : center (alternatingGroup (Fin n)) = ⊥ := alternatingGroup.center_eq_bot (by omega)
  let eq : alternatingGroup (Fin n) ⧸ center (alternatingGroup (Fin n)) ≃*
      alternatingGroup (Fin n) := (QuotientGroup.quotientMulEquivOfEq hc).trans
    QuotientGroup.quotientBot
  refine ⟨?_, eq.isSimpleGroup⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin n))) with
    h | h
  · exfalso
    have htop : center (alternatingGroup (Fin n)) = ⊤ := by
      refine eq_top_iff.2 fun a _ => mem_center_iff.2 fun b => ?_
      have hab : _ ∈ commutator (alternatingGroup (Fin n)) :=
        commutator_mem_commutator (mem_top b) (mem_top a)
      rw [h, mem_bot] at hab
      exact commutatorElement_eq_one_iff_mul_comm.1 hab
    exact bot_ne_top (hc.symm.trans htop)
  · exact h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen

namespace CFSG.LocalAnalysis.GLTheoremA.S11

public theorem y10xD_not_comm {Δ : Type} [Group Δ] (h : CFSG.Open.IsQuasisimple Δ) :
    ¬ (∀ a b : Δ, a * b = b * a) := by
  intro hc
  obtain ⟨-, hsimp⟩ := h
  have hcen : Subgroup.center Δ = ⊤ :=
    eq_top_iff.2 fun a _ => Subgroup.mem_center_iff.2 fun g => hc g a
  have hss : Subsingleton (Δ ⧸ Subgroup.center Δ) := by
    rw [hcen]
    exact QuotientGroup.subsingleton_quotient_top
  exact (not_nontrivial_iff_subsingleton.2 hss) hsimp.toNontrivial

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12a2
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22a_le_of_isSubnormal {A B : Subgroup G} (h : IsSubnormal A B) : A ≤ B := by
  induction h with
  | refl H => exact le_rfl
  | step hHM _ _ ih => exact hHM.trans ih

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12a2

namespace CFSG.EvenSporadicStandard.HNRecog.GH73
open CFSG.Open (ordA ordTwistedA ordBC ordRee)

public theorem gh73x_ordRee_mod {q : ℕ} (hq : q % 16 = 3 ∨ q % 16 = 11) :
    ordRee q % 16 = 8 := by
  show q ^ 3 * (q ^ 3 + 1) * (q - 1) % 16 = 8
  rcases hq with h | h
  · have h1 : q ≡ 3 [MOD 16] := by unfold Nat.ModEq; omega
    have h2 : q - 1 ≡ 2 [MOD 16] := by unfold Nat.ModEq; omega
    have h3 := ((h1.pow 3).mul ((h1.pow 3).add_right 1)).mul h2
    unfold Nat.ModEq at h3
    exact h3.trans (by norm_num)
  · have h1 : q ≡ 11 [MOD 16] := by unfold Nat.ModEq; omega
    have h2 : q - 1 ≡ 10 [MOD 16] := by unfold Nat.ModEq; omega
    have h3 := ((h1.pow 3).mul ((h1.pow 3).add_right 1)).mul h2
    unfold Nat.ModEq at h3
    exact h3.trans (by norm_num)

end CFSG.EvenSporadicStandard.HNRecog.GH73

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem ordBC_two_mul_gcd (q : ℕ) :
    ordBC 2 q * Nat.gcd 2 (q - 1) = q ^ 4 * ((q ^ 2 - 1) * (q ^ 4 - 1)) := by
  unfold ordBC
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h, Finset.prod_pair (by norm_num)]
  have hg : Nat.gcd 2 (q - 1) ∣ q ^ (2 * 2) * ((q ^ (2 * 1) - 1) * (q ^ (2 * 2) - 1)) := by
    refine Dvd.dvd.mul_left ?_ _
    refine Dvd.dvd.mul_right ?_ _
    refine (Nat.gcd_dvd_right _ _).trans ?_
    simpa using Nat.sub_dvd_pow_sub_pow q 1 2
  rw [Nat.div_mul_cancel hg]

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open scoped commutatorElement

public theorem _root_.CFSG.AGLEmbedding.le_center_or_eq_top_of_normal_quasisimple {W : Type} [Group W] (hq : CFSG.Open.IsQuasisimple W)
    (N : Subgroup W) [N.Normal] : N ≤ Subgroup.center W ∨ N = ⊤ := by
  have := hq.2
  have hmapN : (N.map (QuotientGroup.mk' (Subgroup.center W))).Normal :=
    Subgroup.Normal.map ‹N.Normal› _ (QuotientGroup.mk'_surjective _)
  rcases hmapN.eq_bot_or_eq_top with h | h
  · left
    intro n hn
    have : QuotientGroup.mk' (Subgroup.center W) n ∈ N.map (QuotientGroup.mk' (Subgroup.center W)) :=
      Subgroup.mem_map_of_mem _ hn
    rw [h] at this
    simpa [QuotientGroup.eq_one_iff] using this
  · right
    have key : ∀ (n m z : W), z ∈ Subgroup.center W → ⁅n * z, m⁆ = ⁅n, m⁆ := by
      intro n m z hz
      have hc : Commute z m := ((Subgroup.mem_center_iff.1 hz) m).symm
      have h1 : z * m * z⁻¹ = m := hc.mul_inv_cancel
      calc ⁅n * z, m⁆ = n * (z * m * z⁻¹) * n⁻¹ * m⁻¹ := by
            simp [commutatorElement_def, mul_assoc]
        _ = ⁅n, m⁆ := by rw [h1]; simp [commutatorElement_def]
    have hdec : ∀ w : W, ∃ n ∈ N, ∃ z ∈ Subgroup.center W, w = n * z := by
      intro w
      have : QuotientGroup.mk' (Subgroup.center W) w ∈ N.map (QuotientGroup.mk' (Subgroup.center W)) := by
        rw [h]; trivial
      obtain ⟨n, hn, hnw⟩ := this
      refine ⟨n, hn, n⁻¹ * w, ?_, by simp⟩
      have : (n⁻¹ * w : W) ∈ (QuotientGroup.mk' (Subgroup.center W)).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hnw]; simp
      simpa using this
    have hcomm : ⁅(⊤ : Subgroup W), ⊤⁆ ≤ N := by
      rw [Subgroup.commutator_le]
      intro a _ b _
      obtain ⟨n₁, hn₁, z₁, hz₁, rfl⟩ := hdec a
      obtain ⟨n₂, hn₂, z₂, hz₂, rfl⟩ := hdec b
      rw [key _ _ _ hz₁, ← commutatorElement_inv, key _ _ _ hz₂, commutatorElement_inv]
      exact Subgroup.commutator_le_right N N (Subgroup.commutator_mem_commutator hn₁ hn₂)
    have : (⊤ : Subgroup W) ≤ N := by
      have := hq.1
      rw [commutator_def] at this
      rw [← this]
      exact hcomm
    exact top_le_iff.1 this

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LargeExtraspecial.A2Mod.FrF
open CFSG.Open

public theorem ordF4_two_eq : ordF4 2 = 2 ^ 24 * 197358525 := by decide

end CFSG.LargeExtraspecial.A2Mod.FrF

namespace CFSG.GH74.GLS.TwoThin
open CFSG.Open (ordA ordSuzuki)

public theorem ordA_two_three : ordA 2 3 = 5616 := by decide +kernel

end CFSG.GH74.GLS.TwoThin

namespace CFSG.GH74.Generic.S3

public theorem ordA_one_eight : CFSG.Open.ordA 1 8 = 504 := by decide

end CFSG.GH74.Generic.S3

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {A : Subgroup G}

public theorem isQuasisimple_map_conj (hq : CFSG.Open.IsQuasisimple A) (g : G) :
    CFSG.Open.IsQuasisimple (A.map (MulAut.conj g).toMonoidHom) := by
  let e : A ≃* A.map (MulAut.conj g).toMonoidHom :=
    A.equivMapOfInjective _ (MulAut.conj g).injective
  obtain ⟨hp, hs⟩ := hq
  have hc : (center A).map (e : A →* A.map (MulAut.conj g).toMonoidHom) =
      center (A.map (MulAut.conj g).toMonoidHom) :=
    map_center_eq e
  refine ⟨?_, (QuotientGroup.congr _ _ e hc).symm.isSimpleGroup⟩
  rw [_root_.commutator_def] at hp ⊢
  rw [← map_top_of_surjective (e : A →* A.map (MulAut.conj g).toMonoidHom) e.surjective,
    ← map_commutator, hp]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

public theorem _root_.CFSG.AGLEmbedding.le_center_of_normal_of_isPGroup_two {Q : Type*} [Group Q] [Finite Q]
    (hQ : CFSG.Open.IsQuasisimple Q) {N : Subgroup Q} (hNn : N.Normal) (hN2 : IsPGroup 2 N) :
    N ≤ Subgroup.center Q := by
  have : IsSimpleGroup (Q ⧸ Subgroup.center Q) := hQ.2
  let π : Q →* Q ⧸ Subgroup.center Q := QuotientGroup.mk' _
  have hMnorm : (N.map π).Normal := hNn.map π (QuotientGroup.mk'_surjective _)
  have hM2 : IsPGroup 2 (N.map π) := hN2.map π
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.map π) with hM | hM
  · rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hM
  · exfalso
    have : Nontrivial (Q ⧸ Subgroup.center Q) := hQ.2.toNontrivial
    have hM2' : IsPGroup 2 (Q ⧸ Subgroup.center Q) := (hM ▸ hM2).of_equiv Subgroup.topEquiv
    have hcenter : Subgroup.center (Q ⧸ Subgroup.center Q) = ⊤ := by
      rcases Subgroup.Normal.eq_bot_or_eq_top
        (Subgroup.center (Q ⧸ Subgroup.center Q)) with h | h
      · exact absurd h (IsPGroup.bot_lt_center hM2').ne'
      · exact h
    have : IsMulCommutative (Q ⧸ Subgroup.center Q) :=
      Subgroup.center_eq_top_iff.mp hcenter
    have hcomm : commutator (Q ⧸ Subgroup.center Q) = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      exact Subgroup.mem_centralizer_iff.mpr (fun y _ => mul_comm y x)
    have hcommtop : commutator (Q ⧸ Subgroup.center Q) = ⊤ := by
      have h := Subgroup.map_commutator (H₁ := (⊤ : Subgroup Q)) (H₂ := ⊤) π
      rw [show (⁅(⊤ : Subgroup Q), ⊤⁆ : Subgroup Q) = ⊤ from hQ.1, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)] at h
      exact h.symm
    rw [hcomm] at hcommtop
    exact bot_ne_top hcommtop

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.StandardType
open CFSG.Open

public lemma ordTwistedD_one_le_one (k : ℕ) : ordTwistedD k 1 ≤ 1 := by
  rcases k with _ | _ | k
  · unfold ordTwistedD; norm_num
  · unfold ordTwistedD; norm_num
  · rw [show ordTwistedD (k + 2) 1 = 0 by simp [ordTwistedD]]; omega

end CFSG.StandardType

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_eq_self_of_component {X : Type*} [Group X] {L : Subgroup X}
    (hL : IsComponentOf L ⊤) : ⁅L, L⁆ = L := by
  have h1 : (⊤ : Subgroup ↥L).map L.subtype = L := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h2 : ⁅(⊤ : Subgroup ↥L), (⊤ : Subgroup ↥L)⁆ = ⊤ := hL.2.2.1
  calc ⁅L, L⁆ = ⁅(⊤ : Subgroup ↥L).map L.subtype, (⊤ : Subgroup ↥L).map L.subtype⁆ := by rw [h1]
    _ = Subgroup.map L.subtype ⁅(⊤ : Subgroup ↥L), (⊤ : Subgroup ↥L)⁆ :=
      (Subgroup.map_commutator _ _ _).symm
    _ = L := by rw [h2, h1]

end CFSG.AGLEmbedding

namespace CFSG.StandardType.TableCRes
open CFSG.Open

public theorem isSubnormal_of_normal_trans {G : Type*} [Group G] {H N T : Subgroup G}
    (hH : IsSubnormal H N) (hNT : N ≤ T) (hN : (N.subgroupOf T).Normal) :
    IsSubnormal H T := by
  revert hNT hN
  induction hH with
  | refl _ => exact fun hNT hN => IsSubnormal.step hNT hN (IsSubnormal.refl T)
  | step hHM hNorm _ ih => exact fun hNT hN => IsSubnormal.step hHM hNorm (ih hNT hN)

end CFSG.StandardType.TableCRes

namespace CFSG.AGLEmbedding.TrialityTwo

public theorem ordD_four_two : CFSG.Open.ordD 4 (2 ^ 1) = 174182400 := by decide

end CFSG.AGLEmbedding.TrialityTwo

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem centralizes_fstar_aux_isSubnormal_map {Y Z : Type} [Group Y] [Group Z] (π : Y →* Z)
    {A B : Subgroup Y} (h : CFSG.Open.IsSubnormal A B) :
    CFSG.Open.IsSubnormal (A.map π) (B.map π) := by
  induction h with
  | refl H => exact CFSG.Open.IsSubnormal.refl _
  | @step H M K hHM hnorm hMK ih =>
    refine CFSG.Open.IsSubnormal.step (Subgroup.map_mono hHM) ?_ ih
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨n₀, hn₀, hnn₀⟩ := hn
    obtain ⟨g₀, hg₀, hgg₀⟩ := g.2
    have h1 := hnorm.conj_mem ⟨n₀, hHM hn₀⟩ hn₀ ⟨g₀, hg₀⟩
    refine ⟨g₀ * n₀ * g₀⁻¹, h1, ?_⟩
    rw [map_mul, map_mul, map_inv, hnn₀, hgg₀]
    rfl

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.ClassicalInvolution.NDB.Exotic
open CFSG.Open
variable {X : Type*} [Group X]

public theorem _root_.CFSG.AGLEmbedding.commutator_eq_self_of_open_isQuasisimple {B : Subgroup X} (h : CFSG.Open.IsQuasisimple ↥B) : ⁅B, B⁆ = B := by
  have h1 := congrArg (Subgroup.map B.subtype) h.1
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h1
  exact h1

end CFSG.ClassicalInvolution.NDB.Exotic

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.rsodd_center_eq_bot {Y : Type} [Group Y] [Finite Y]
    (hq : CFSG.Open.IsQuasisimple Y) (hs : IsSimpleGroup Y) : Subgroup.center Y = ⊥ := by
  have hn : Nontrivial (Y ⧸ Subgroup.center Y) := hq.2.toNontrivial
  rcases (Subgroup.center Y).normal_of_characteristic.eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    have : Subsingleton (Y ⧸ Subgroup.center Y) := by
      rw [h]; exact QuotientGroup.subsingleton_quotient_top
    exact not_subsingleton _ this

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns

namespace CFSG.StandardType
open CFSG
open CFSG.Open

end CFSG.StandardType

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open scoped commutatorElement

public theorem isSubnormal_of_le_normalizer {Q : Type*} [Group Q] {C M : Subgroup Q}
    (hMC : M ≤ C) (hn : C ≤ Subgroup.normalizer (M : Set Q)) : IsSubnormal M C :=
  IsSubnormal.step hMC ((Subgroup.normal_subgroupOf_iff_le_normalizer hMC).2 hn)
    (IsSubnormal.refl C)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem isSubnormal_of_normal {F : Subgroup Q} (hF : F.Normal) : IsSubnormal F ⊤ :=
  IsSubnormal.step le_top (hF.subgroupOf ⊤) (IsSubnormal.refl ⊤)

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.GH74.Generic.S3.L3Ord
open CFSG.Open (ordA ordTwistedA ordBC ordG2 ordTrialityD4 ordRee)

public theorem pow_dvd_ordTrialityD4 (q : ℕ) : q ^ 12 ∣ ordTrialityD4 q :=
  ⟨(q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1), by unfold ordTrialityD4; ring⟩

end CFSG.GH74.Generic.S3.L3Ord

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem pow_dvd_ordG2 (q : ℕ) : q ^ 6 ∣ ordG2 q := by
  unfold ordG2
  exact ⟨(q ^ 6 - 1) * (q ^ 2 - 1), mul_assoc _ _ _⟩

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
variable {W : Type} [CommGroup W] [Finite W] {L : Subgroup (MulAut W)}

omit [Finite W] in
public theorem s16t3_perfect_of_quasisimple (hq : CFSG.Open.IsQuasisimple ↥L) :
    ⁅L, L⁆ = L := by
  have htop : commutator ↥L = ⊤ := hq.1
  have hmap := congrArg (Subgroup.map (L.subtype : ↥L →* MulAut W)) htop
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, L.range_subtype] at hmap
  exact hmap

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.Vol2.Ch10.SecA
open CFSG.Open
open scoped IsMulCommutative commutatorElement

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22a_isQuasisimple_of_simple {X : Type} [Group X] [hs : IsSimpleGroup X]
    (hnc : ∃ a b : X, a * b ≠ b * a) : CFSG.Open.IsQuasisimple X := by
  have hcen : Subgroup.center X = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      exact hab (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top a) b).symm
  refine ⟨?_, ?_⟩
  · rcases hs.eq_bot_or_eq_top_of_normal (commutator X) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      have hc : ⁅a, b⁆ ∈ commutator X :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
      exact hab hc
    · exact h
  · exact ((QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot).isSimpleGroup

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.ClassicalInvolution.Q3.TL4

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.ClassicalInvolution.Q3.Q3Y

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.isSimpleGroup_of_quasisimple_of_center_bot_lin {M : Type} [Group M] (hq : CFSG.Open.IsQuasisimple M)
    (hcen : Subgroup.center M = ⊥) : IsSimpleGroup M := by
  have e : M ⧸ Subgroup.center M ≃* M :=
    (QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot
  have h2 : IsSimpleGroup (M ⧸ Subgroup.center M) := hq.2
  exact MulEquiv.isSimpleGroup e.symm

end CFSG.ClassicalInvolution.Q3.Q3Y

namespace CFSG.ClassicalInvolution.Q3.Q3Y

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p20g_nonab_of_quasisimple {M : Type} [Group M] (hq : CFSG.Open.IsQuasisimple M) :
    ∃ a b : M, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have hsimple : IsSimpleGroup (M ⧸ Subgroup.center M) := hq.2
  have hperf : commutator M = ⊤ := hq.1
  have hcomm : commutator M = ⊥ := by
    rw [eq_bot_iff]
    refine Subgroup.closure_le _ |>.mpr ?_
    rintro _ ⟨a, -, b, -, rfl⟩
    simp [commutatorElement_def, hcon a b]
  have htriv : Subsingleton M := by
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ commutator M := hperf ▸ Subgroup.mem_top a
    have hb : b ∈ commutator M := hperf ▸ Subgroup.mem_top b
    rw [hcomm, Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  have h1 : Subsingleton (M ⧸ Subgroup.center M) :=
    Quotient.instSubsingletonQuotient (QuotientGroup.leftRel (Subgroup.center M))
  obtain ⟨x, y, hxy⟩ := (IsSimpleGroup.toNontrivial (G := M ⧸ Subgroup.center M)).exists_pair_ne
  exact hxy (Subsingleton.elim x y)

end CFSG.ClassicalInvolution.Q3.Q3Y

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem perfect_le_layer_sup_centralizer_aux1 {Y : Type} [Group Y] {A B C : Subgroup Y}
    (h1 : CFSG.Open.IsSubnormal A B) (h2 : CFSG.Open.IsSubnormal B C) :
    CFSG.Open.IsSubnormal A C := by
  induction h1 with
  | refl H => exact h2
  | @step H M K hHM hnorm hMK ih => exact CFSG.Open.IsSubnormal.step hHM hnorm (ih h2)

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16c1610_false_of_isQuasisimple_of_comm {X : Type*} [Group X]
    (hcomm : ∀ a b : X, a * b = b * a) (h : CFSG.Open.IsQuasisimple X) : False := by
  have hcenter : Subgroup.center X = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact hcomm y x
  have hbot : commutator X = ⊥ := (commutator_eq_bot_iff_center_eq_top X).mpr hcenter
  have hperf : commutator X = ⊤ := h.1
  have htopbot : (⊤ : Subgroup X) = ⊥ := hperf ▸ hbot
  have : Subsingleton X := by
    rw [Subgroup.eq_bot_iff_forall] at htopbot
    exact ⟨fun a b => (htopbot a trivial).trans (htopbot b trivial).symm⟩
  have : Subsingleton (X ⧸ Subgroup.center X) := Quotient.instSubsingletonQuotient _
  have hnt : Nontrivial (X ⧸ Subgroup.center X) := h.2.toNontrivial
  obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
  exact hab (Subsingleton.elim a b)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.GLTheoremA.T2021
open CFSG.Open (IsElemAbelian ordG2)

public theorem t2021TD4G2_three_dvd_ordG2 (f : ℕ) : 3 ∣ ordG2 (2 ^ f) := by
  have h : 3 ∣ (2 ^ f) ^ 2 - 1 := by
    rw [show (2 ^ f) ^ 2 = 4 ^ f by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Nat.sub_one_dvd_pow_sub_one 4 f
  unfold ordG2
  exact Dvd.dvd.mul_left h _

end CFSG.LocalAnalysis.GLTheoremA.T2021

namespace CFSG.LocalAnalysis.EvenBN.U5
open Subgroup
open CFSG.Open
open scoped MatrixGroups commutatorElement

public theorem sec38b_normal_two_group_eq_bot {X : Type*} [Group X] [Finite X]
    (hX : CFSG.Open.IsQuasisimple X)
    (hZ : ∀ z ∈ center X, ∀ k : ℕ, z ^ 2 ^ k = 1 → z = 1)
    (Y : Subgroup X) [hYn : Y.Normal] (hY : IsPGroup 2 Y) : Y = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup (X ⧸ center X) := hX.2
  have hmapN : (Y.map (QuotientGroup.mk' (center X))).Normal :=
    hYn.map _ (QuotientGroup.mk'_surjective _)
  have := hmapN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Y.map (QuotientGroup.mk' (center X))) with hb | ht
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨k, hk⟩ := hY ⟨y, hy⟩
    have hyk : y ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    exact Subgroup.mem_bot.2 (hZ y (hb hy) k hyk)
  · exfalso
    have hdec : ∀ x : X, ∃ z ∈ center X, QuotientGroup.mk' Y x = QuotientGroup.mk' Y z := by
      intro x
      have : QuotientGroup.mk' (center X) x ∈ Y.map (QuotientGroup.mk' (center X)) := by
        rw [ht]; exact mem_top _
      obtain ⟨y, hy, hyx⟩ := this
      have hz : y⁻¹ * x ∈ center X := by
        rw [← QuotientGroup.ker_mk' (center X), MonoidHom.mem_ker, map_mul, map_inv, hyx,
          inv_mul_cancel]
      refine ⟨y⁻¹ * x, hz, ?_⟩
      have hy1 : QuotientGroup.mk' Y y = 1 := (QuotientGroup.eq_one_iff y).2 hy
      rw [map_mul, map_inv, hy1, inv_one, one_mul]
    have hcomm : commutator X ≤ Y := by
      rw [_root_.commutator_def]
      refine Subgroup.commutator_le.2 fun g1 _ g2 _ => ?_
      obtain ⟨z1, hz1, e1⟩ := hdec g1
      obtain ⟨z2, hz2, e2⟩ := hdec g2
      have hz12 : ⁅z1, z2⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2
        (Subgroup.mem_center_iff.1 hz2 z1)
      have h1 : QuotientGroup.mk' Y ⁅g1, g2⁆ = 1 := by
        rw [map_commutatorElement, e1, e2, ← map_commutatorElement, hz12, map_one]
      exact (QuotientGroup.eq_one_iff _).1 h1
    have hYtop : Y = ⊤ := top_le_iff.1 (hX.1 ▸ hcomm)
    have : IsPGroup 2 X := by
      subst hYtop
      exact hY.of_equiv Subgroup.topEquiv
    have : Group.IsNilpotent X := IsPGroup.isNilpotent this
    have : Group.IsPerfect X := ⟨hX.1⟩
    have : Nontrivial X := (QuotientGroup.mk'_surjective (center X)).nontrivial
    exact Group.IsPerfect.not_isNilpotent X inferInstance

end CFSG.LocalAnalysis.EvenBN.U5

namespace CFSG.AGLEmbeddingD2.Tits.GN516
open scoped commutatorElement
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.K144I.openQuasisimple_of_simple {Y : Type} [Group Y] (hs : IsSimpleGroup Y)
    (hna : ∃ a b : Y, a * b ≠ b * a) : Open.IsQuasisimple Y := by
  obtain ⟨a, b, hab⟩ := hna
  have hcom : commutator Y = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Y) with h | h
    · exfalso
      apply hab
      have : ⁅a, b⁆ ∈ commutator Y := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h
  have hZ : Subgroup.center Y = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
    · exact h
    · exfalso
      apply hab
      exact Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top a) b |>.symm
  refine ⟨hcom, ?_⟩
  exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).isSimpleGroup

end CFSG.AGLEmbeddingD2.Tits.GN516

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Sp

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.alt6_isQuasisimple : CFSG.Open.IsQuasisimple (alternatingGroup (Fin 6)) := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnc : ¬ IsMulCommutative (alternatingGroup (Fin 6)) := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three]
    simp
  have hcen : Subgroup.center (alternatingGroup (Fin 6)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have hperf : commutator (alternatingGroup (Fin 6)) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  refine ⟨hperf, ?_⟩
  exact ((QuotientGroup.quotientMulEquivOfEq hcen).trans
    (QuotientGroup.quotientBot (G := alternatingGroup (Fin 6)))).isSimpleGroup

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Sp

namespace CFSG.Fischer.Classification.Recognition.SymO
open CFSG.Open
open scoped Nat commutatorElement
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S9.center_ne_top_of_quasisimple (hY : Open.IsQuasisimple Y) : Subgroup.center Y ≠ ⊤ := by
  intro h
  have := hY.2
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (Y ⧸ Subgroup.center Y)
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  exact hpq (QuotientGroup.eq.mpr (h ▸ Subgroup.mem_top _))

end CFSG.Fischer.Classification.Recognition.SymO

namespace CFSG.Quasithin.RonanF615

public theorem _root_.CFSG.ASVolI.burnside_not_commutative_of_quasisimple {L : Type*} [Group L]
    (h : CFSG.Open.IsQuasisimple L) : ¬ ∀ a b : L, a * b = b * a := by
  intro hc
  have hz : Subgroup.center L = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun a => Subgroup.mem_center_iff.mpr fun b => hc b a
  obtain ⟨-, hs⟩ := h
  have : Subsingleton (L ⧸ Subgroup.center L) := by
    rw [hz]
    exact QuotientGroup.subsingleton_quotient_top
  exact (not_subsingleton (L ⧸ Subgroup.center L)) inferInstance

end CFSG.Quasithin.RonanF615

namespace CFSG.QuasithinUnique.L246C127.MAbs
open CFSG.Open
open scoped commutatorElement
variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
public theorem comm_eq_self {K : Subgroup Ω} (hK : IsQuasisimple ↥K) : ⁅K, K⁆ = K := by
  rw [← Subgroup.map_subtype_commutator, hK.1, Subgroup.map_top, Subgroup.range_subtype]

end CFSG.QuasithinUnique.L246C127.MAbs

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem isSubnormal_comap_aux {Y Z : Type} [Group Y] [Group Z] (π : Y →* Z) {A B : Subgroup Z}
    (h : CFSG.Open.IsSubnormal A B) :
    CFSG.Open.IsSubnormal (A.comap π) (B.comap π) := by
  induction h with
  | refl H => exact CFSG.Open.IsSubnormal.refl _
  | @step H M K hHM hnorm hMK ih =>
    refine CFSG.Open.IsSubnormal.step (Subgroup.comap_mono hHM) ?_ ih
    refine ⟨fun n hn g => ?_⟩
    have hnM : π n.1 ∈ M := n.2
    have hgM : π g.1 ∈ M := g.2
    have h1 := hnorm.conj_mem ⟨π n.1, hnM⟩ hn ⟨π g.1, hgM⟩
    change π (g.1 * n.1 * g.1⁻¹) ∈ H
    rw [map_mul, map_mul, map_inv]
    exact h1

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.LocalAnalysis.GLTheoremA.SFM5
open CFSG.Open

public theorem isSubnormal_bot_or_eq {Y : Type} [Group Y] {A K : Subgroup Y} (h : IsSubnormal A K) :
    IsSimpleGroup ↥K → A = ⊥ ∨ A = K := by
  induction h with
  | refl H => intro _; exact Or.inr rfl
  | @step H M K' hHM hn hMK ih =>
    intro hK'
    rcases ih hK' with hM | hM
    · exact Or.inl (le_bot_iff.1 (hM ▸ hHM))
    · subst hM
      have := hK'
      rcases Subgroup.Normal.eq_bot_or_eq_top (H.subgroupOf M) with h1 | h1
      · left
        ext x
        constructor
        · intro hx
          have hx' : (⟨x, hHM hx⟩ : ↥M) ∈ H.subgroupOf M := Subgroup.mem_subgroupOf.2 hx
          rw [h1, Subgroup.mem_bot] at hx'
          exact Subgroup.mem_bot.2 (congrArg Subtype.val hx')
        · intro hx
          rw [Subgroup.mem_bot] at hx
          rw [hx]
          exact H.one_mem
      · right
        exact le_antisymm hHM (Subgroup.subgroupOf_eq_top.1 h1)

end CFSG.LocalAnalysis.GLTheoremA.SFM5

namespace CFSG.ClassicalInvolution.Q3.TL4
open CFSG
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isSubnormal_open {W : Subgroup G} (hW : W.IsSubnormal) : CFSG.Open.IsSubnormal W ⊤ := by
  induction hW with
  | top => exact CFSG.Open.IsSubnormal.refl _
  | step H K hHK _ hN ih => exact CFSG.Open.IsSubnormal.step hHK hN ih

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.Open
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_component_ne_bot {Y : Subgroup (MulAut W)} {L : Subgroup (MulAut W)}
    (hL : IsComponentOf L Y) : L ≠ ⊥ := by
  rw [← Subgroup.nontrivial_iff_ne_bot]
  have := hL.2.2.2
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥L ⧸ Subgroup.center ↥L)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨a, b, fun h => hab (congrArg QuotientGroup.mk h)⟩

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

namespace CFSG.ClassicalInvolution.Q3.Q3T
open CFSG
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.AGLEmbedding.LeviBlock.spFlag_not_isSolvable (hX : CFSG.Open.IsQuasisimple X) :
    ¬ Group.IsSolvable X := by
  intro hs
  have : Nontrivial (X ⧸ Subgroup.center X) := hX.2.toNontrivial
  have : Nontrivial X := (QuotientGroup.mk'_surjective (Subgroup.center X)).nontrivial
  have h := Group.IsSolvable.commutator_lt_top_of_nontrivial X
  rw [hX.1] at h
  exact lt_irrefl _ h

end CFSG.ClassicalInvolution.Q3.Q3T

namespace CFSG.GH74.Generic.BProg.B2.T1G2
open CFSG
open CFSG.Open

public theorem ordA_four_eq (q : ℕ) :
    ordA 4 q = q ^ 10 * ((q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) / Nat.gcd 5 (q - 1) := by
  unfold ordA
  rw [show 4 * (4 + 1) / 2 = 10 by rfl, show Finset.Icc 2 (4 + 1) = {2, 3, 4, 5} by rfl]
  simp [Finset.prod_insert, mul_assoc]

end CFSG.GH74.Generic.BProg.B2.T1G2

namespace CFSG.GH74.Generic.BProg.B2.T1G2
open CFSG
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Gomi1P.gomiOddD_ordA_three_eq (q : ℕ) :
    ordA 3 q = q ^ 6 * ((q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1)) / Nat.gcd 4 (q - 1) := by
  unfold ordA
  rw [show 3 * (3 + 1) / 2 = 6 by rfl, show Finset.Icc 2 (3 + 1) = {2, 3, 4} by rfl]
  simp [Finset.prod_insert, mul_assoc]

end CFSG.GH74.Generic.BProg.B2.T1G2

namespace CFSG.LargeExtraspecial.S12Insp4
open CFSG.Open

public theorem pow_dvd_ordE8 (q : ℕ) : q ^ 120 ∣ ordE8 q := by
  unfold ordE8
  simp only [mul_assoc]
  exact dvd_mul_right _ _

end CFSG.LargeExtraspecial.S12Insp4

namespace CFSG.LargeExtraspecial.S12Insp4
open CFSG.Open

public theorem pow_dvd_ordF4 (q : ℕ) : q ^ 24 ∣ ordF4 q := by
  unfold ordF4
  simp only [mul_assoc]
  exact dvd_mul_right _ _

end CFSG.LargeExtraspecial.S12Insp4

namespace CFSG.AGLEmbedding.LeviBlock

end CFSG.AGLEmbedding.LeviBlock

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns

public theorem normal_central_or_eq {H : Type*} [Group H] {Q N : Subgroup H} (hQ : CFSG.Open.IsQuasisimple ↥Q)
    (hNQ : N ≤ Q) (hnorm : ∀ q ∈ Q, ∀ n ∈ N, q * n * q⁻¹ ∈ N) :
    (∀ n ∈ N, ∀ q ∈ Q, n * q = q * n) ∨ N = Q := by
  have hN : (N.subgroupOf Q).Normal := ⟨fun n hn a => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hnorm a a.2 n hn⟩
  obtain ⟨hperf, hs⟩ := hQ
  have hnorm' : ((N.subgroupOf Q).map (QuotientGroup.mk' (Subgroup.center ↥Q))).Normal :=
    Subgroup.Normal.map hN (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  rcases hs.eq_bot_or_eq_top_of_normal ((N.subgroupOf Q).map (QuotientGroup.mk' (Subgroup.center ↥Q)))
    with h | h
  · left
    intro n hn q hq
    have h1 : QuotientGroup.mk' (Subgroup.center ↥Q) ⟨n, hNQ hn⟩ ∈
        (N.subgroupOf Q).map (QuotientGroup.mk' (Subgroup.center ↥Q)) :=
      Subgroup.mem_map_of_mem _ ((Subgroup.mem_subgroupOf).2 hn)
    rw [h, Subgroup.mem_bot] at h1
    have hc := (QuotientGroup.eq_one_iff _).mp h1
    have := (Subgroup.mem_center_iff.mp hc) ⟨q, hq⟩
    exact (congrArg Subtype.val this).symm
  · right
    have hsup : N.subgroupOf Q ⊔ Subgroup.center ↥Q = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center ↥Q)) (N.subgroupOf Q)
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hle : commutator ↥Q ≤ N.subgroupOf Q :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup
    rw [hperf] at hle
    exact le_antisymm hNQ (Subgroup.subgroupOf_eq_top.mp (top_le_iff.mp hle))

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16c13bc_not_quasisimple_of_isPGroup {K : Type} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hK : CFSG.Open.IsQuasisimple K) (hpg : IsPGroup p K) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hperf, hs⟩ := hK
  have : Group.IsPerfect K := ⟨hperf⟩
  have := hs.toNontrivial
  have : Nontrivial K := (QuotientGroup.mk'_surjective (Subgroup.center K)).nontrivial
  exact Group.IsPerfect.not_isNilpotent K (hpg.isNilpotent)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open Subgroup
open scoped MatrixGroups

public theorem r1asm_center_eq_bot {G : Type} [Group G] (hq : CFSG.Open.IsQuasisimple G)
    (hs : IsSimpleGroup G) : center G = ⊥ := by
  refine (hs.eq_bot_or_eq_top_of_normal (center G)).resolve_right fun h => ?_
  have := hq.2
  obtain ⟨x, hx⟩ := exists_ne (1 : G ⧸ center G)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff g).2 (h ▸ mem_top g))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.Quasithin.H13.Ch4.J4KX
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.GSThmB.Eight2.Three.open_inf {K M : Subgroup G} (hK : IsSubnormal K M) (N : Subgroup G) :
    IsSubnormal (K ⊓ N) (M ⊓ N) := by
  induction hK with
  | refl H => exact IsSubnormal.refl _
  | @step H M' K' h1 h2 h3 ih =>
    refine IsSubnormal.step (inf_le_inf_right N h1) ?_ ih
    rw [Subgroup.normal_subgroupOf_iff (inf_le_inf_right N h1)]
    rw [Subgroup.normal_subgroupOf_iff h1] at h2
    intro h g hh hg
    exact Subgroup.mem_inf.mpr ⟨h2 h g hh.1 hg.1, N.mul_mem (N.mul_mem hg.2 hh.2) (N.inv_mem hg.2)⟩

end CFSG.Quasithin.H13.Ch4.J4KX

namespace CFSG.Goldschmidt
open CFSG.Open

public theorem glue_nonabelian {G : Type} [Group G] {K : Subgroup G} (hK : IsComponentOf K ⊤) :
    ∃ a b : K, a * b ≠ b * a := by
  obtain ⟨-, -, -, hs⟩ := hK
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_ne (1 : K ⧸ Subgroup.center K)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_center_iff.mpr fun y => h y g))

end CFSG.Goldschmidt

namespace CFSG.ClassicalInvolution.Q3

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22th_simple {K : Type} [Group K]
    (hK : CFSG.Open.IsQuasisimple K) (hZ : Subgroup.center K = ⊥) :
    IsSimpleGroup K ∧ ∃ a b : K, a * b ≠ b * a := by
  have hs : IsSimpleGroup (K ⧸ Subgroup.center K) := hK.2
  let e : K ⧸ Subgroup.center K ≃* K :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have hK' : IsSimpleGroup K := e.symm.isSimpleGroup
  refine ⟨hK', ?_⟩
  by_contra hab
  push Not at hab
  have hcomm : commutator K = ⊥ := by
    rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact hab y x
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  have h1 : ∀ z : K, z = 1 := by
    intro z
    have : z ∈ commutator K := by
      rw [hK.1]
      exact Subgroup.mem_top z
    rw [hcomm, Subgroup.mem_bot] at this
    exact this
  exact hxy ((h1 x).trans (h1 y).symm)

end CFSG.ClassicalInvolution.Q3

namespace CFSG.CGT.PushingUpLit.CGT6.Diag.Sel
open CFSG
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16t3_quasisimple_ne_bot {K : Subgroup (MulAut V)} (hK : CFSG.Open.IsQuasisimple ↥K) :
    K ≠ ⊥ := by
  intro hbot
  have hnt : Nontrivial (↥K ⧸ Subgroup.center ↥K) := hK.2.toNontrivial
  have hone : ∀ k : ↥K, k = 1 := fun k => Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ k.2))
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥K ⧸ Subgroup.center ↥K)
  obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (by rw [hone k₁, hone k₂])

end CFSG.CGT.PushingUpLit.CGT6.Diag.Sel

namespace CFSG.StandardType.FieldFiveRank

public theorem not_dvd_ordE6 : ¬ 5 ^ 3 ∣ CFSG.Open.ordE6 2 := by
  unfold CFSG.Open.ordE6
  norm_num

end CFSG.StandardType.FieldFiveRank

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434Exc

public theorem not_five_cube_dvd_CFSG.Open.ordF4_two : ¬ 5 ^ 3 ∣ CFSG.Open.ordF4 2 := by
  unfold CFSG.Open.ordF4
  norm_num

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434Exc

namespace CFSG.RankThree.GF2n.Tim79a

public theorem bar_isQuasisimple {G : Type*} [Group G] [IsSimpleGroup G] (hG : ¬ IsMulCommutative G) :
    CFSG.Open.IsQuasisimple G := by
  have hcomm : commutator G = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (commutator G) with h | h
    · exact absurd ((commutator_eq_bot_iff G).mp h) hG
    · exact h
  have hcenter : Subgroup.center G = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center G) with h | h
    · exact h
    · exact absurd (Subgroup.center_eq_top_iff.mp h) hG
  refine And.intro hcomm ?_
  exact ((QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot).isSimpleGroup

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.ComponentClassification.CatFactsL4U4.Inner82
open CFSG
open CFSG.Open

public theorem ordA_one_le (Q : ℕ) : ordA 1 Q ≤ Q ^ 3 := by
  unfold ordA
  rw [show 1 * (1 + 1) / 2 = 1 by rfl, pow_one, show Finset.Icc 2 (1 + 1) = {2} by rfl,
    Finset.prod_singleton]
  calc Q * (Q ^ 2 - 1) / Nat.gcd (1 + 1) (Q - 1) ≤ Q * (Q ^ 2 - 1) := Nat.div_le_self _ _
    _ ≤ Q * Q ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = Q ^ 3 := by ring

end CFSG.ComponentClassification.CatFactsL4U4.Inner82

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.N3.kd291_ne_bot_of_quasisimple (L : Subgroup X) (hq : CFSG.Open.IsQuasisimple ↥L) : L ≠ ⊥ := by
  have : IsSimpleGroup (↥L ⧸ center ↥L) := hq.2
  have : Nontrivial ↥L := (QuotientGroup.mk'_surjective (N := center ↥L)).nontrivial
  exact (Subgroup.nontrivial_iff_ne_bot L).mp inferInstance

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29

namespace CFSG.QuasithinUnique.L246C127.AltBig

public theorem quasisimple_ne_bot {G : Type} [Group G] {E : Subgroup G}
    (h : CFSG.Open.IsQuasisimple ↥E) : E ≠ ⊥ := by
  have hq : Nontrivial (↥E ⧸ Subgroup.center ↥E) := h.2.toNontrivial
  have hsurj : Function.Surjective (QuotientGroup.mk : ↥E → ↥E ⧸ Subgroup.center ↥E) :=
    QuotientGroup.mk_surjective
  have hE : Nontrivial ↥E := hsurj.nontrivial
  exact (Subgroup.nontrivial_iff_ne_bot E).mp hE

end CFSG.QuasithinUnique.L246C127.AltBig

namespace CFSG.ClassicalInvolution.Balance.Bootstrap

public theorem not_commutes_self_of_isQuasisimple {X : Type*} [Group X] {L : Subgroup X}
    (hq : CFSG.Open.IsQuasisimple ↥L) : ¬ ∀ x ∈ L, ∀ y ∈ L, x * y = y * x := by
  intro h
  have : Nontrivial (↥L ⧸ Subgroup.center ↥L) := hq.2.toNontrivial
  obtain ⟨u, hu⟩ := exists_ne (1 : ↥L ⧸ Subgroup.center ↥L)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  apply hu
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro g
  exact Subtype.ext (h g g.2 x x.2)

end CFSG.ClassicalInvolution.Balance.Bootstrap

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm
open CFSG.Open
open Subgroup
variable {Z : Type} [Group Z] [Finite Z]

omit [Finite Z] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.isSimpleGroup_of_isComponentOf_of_center_eq_bot {K : Subgroup Z} (hK : IsComponentOf K ⊤)
    (hcen : Subgroup.center ↥K = ⊥) : IsSimpleGroup ↥K ∧ ∃ a b : ↥K, a * b ≠ b * a := by
  have hsimp := hK.2.2.2
  have : IsSimpleGroup ↥K := by
    have e : (↥K ⧸ Subgroup.center ↥K) ≃* ↥K :=
      (QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot
    exact e.symm.isSimpleGroup
  refine ⟨inferInstance, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx1⟩ := exists_ne (1 : ↥K)
  have hcomm : IsMulCommutative ↥K := ⟨⟨fun a b => hcon a b⟩⟩
  have h1 : commutator ↥K = ⊥ := (commutator_eq_bot_iff _).mpr hcomm
  have h2 : commutator ↥K = ⊤ := hK.2.2.1
  have hx : x ∈ commutator ↥K := by
    rw [h2]
    exact mem_top x
  rw [h1, Subgroup.mem_bot] at hx
  exact hx1 hx

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

public theorem ordSuzuki_le {q : ℕ} (hq : 2 ≤ q) : ordSuzuki q ≤ q ^ (3 * 2) := by
  unfold ordSuzuki
  have h3 : q ^ 2 + 1 ≤ q ^ 3 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    rw [this]
    nlinarith
  calc q ^ 2 * (q ^ 2 + 1) * (q - 1) ≤ q ^ 2 * q ^ 3 * q := by
        gcongr; exact Nat.sub_le _ _
    _ = q ^ 6 := by ring
    _ ≤ q ^ (3 * 2) := le_rfl

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L83
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_of_isSubnormal_of_commutator_eq {S I K X : Subgroup G} (hK : IsSubnormal K X)
    (hSX : S ≤ X) (hIK : I ≤ K) (hS : (⁅S, I⁆ : Subgroup G) = S) : S ≤ K := by
  induction hK with
  | refl => exact hSX
  | @step H M X' hHM hn _ ih =>
    have hSM : S ≤ M := ih hSX (hIK.trans hHM)
    have hMN : M ≤ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hHM).1 hn
    rw [← hS, Subgroup.commutator_le]
    intro s hs i hi
    rw [commutatorElement_def]
    have h1 : s * i * s⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.1 (hMN (hSM hs)) i).1 (hIK hi)
    exact H.mul_mem h1 (H.inv_mem (hIK hi))

end CFSG.LocalAnalysis.GLTheoremA.S8.L83

namespace CFSG.Fischer.Classification.Recognition.SymO
open CFSG.Open
open scoped Nat commutatorElement
variable {X : Type*} [Group X]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.ONPair.isSubnormal_inf_eq_bot_or_le {A C S : Subgroup X} (h : IsSubnormal A C) (hSC : S ≤ C)
    (hS : IsSimpleGroup S) : A ⊓ S = ⊥ ∨ S ≤ A := by
  induction h with
  | refl => exact Or.inr hSC
  | @step A M C hAM hn _ ih =>
    rcases ih hSC with h | h
    · exact Or.inl (eq_bot_iff.mpr ((inf_le_inf_right S hAM).trans h.le))
    · rw [Subgroup.normal_subgroupOf_iff hAM] at hn
      have hN : (A.subgroupOf S).Normal := by
        refine ⟨fun x hx g => ?_⟩
        rw [Subgroup.mem_subgroupOf] at hx ⊢
        simpa using hn _ _ hx (h g.2)
      rcases hS.eq_bot_or_eq_top_of_normal (A.subgroupOf S) with h' | h'
      · exact Or.inl (disjoint_iff.mp (Subgroup.subgroupOf_eq_bot.mp h'))
      · exact Or.inr (Subgroup.subgroupOf_eq_top.mp h')

end CFSG.Fischer.Classification.Recognition.SymO

namespace CFSG.HardMathSupport.Solomon.Coordinator

public theorem i227rk_isQuasisimple_map {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Injective f) {K : Subgroup X} (hK : CFSG.Open.IsQuasisimple K) :
    CFSG.Open.IsQuasisimple (K.map f) := by
  set e : K ≃* K.map f := K.equivMapOfInjective f hf
  obtain ⟨hp, hs⟩ := hK
  have hc : (Subgroup.center K).map (e : K →* K.map f) = Subgroup.center (K.map f) :=
    Subgroup.map_center_eq e
  let e' := QuotientGroup.congr _ _ e hc
  refine ⟨?_, e'.symm.isSimpleGroup⟩
  rw [_root_.commutator_def] at hp ⊢
  rw [← Subgroup.map_top_of_surjective (e : K →* K.map f) e.surjective,
    ← Subgroup.map_commutator, hp]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremA.I142N
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isSubnormal_trans' {A B C : Subgroup G} (h₁ : IsSubnormal A B) (h₂ : IsSubnormal B C) :
    IsSubnormal A C := by
  induction h₁ with
  | refl => exact h₂
  | step hAM hn _ ih => exact IsSubnormal.step hAM hn (ih h₂)

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.LocalAnalysis.GLTheoremA.I142N
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isSubnormal_le {A X : Subgroup G} (h : IsSubnormal A X) : A ≤ X := by
  induction h with
  | refl => exact le_rfl
  | step hAM _ _ ih => exact hAM.trans ih

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.OddStandard.SmallF3.HypA2
open CFSG.Open

public theorem _root_.CFSG.ComponentClassification.GSThmB.Catalog7Std.Om8.eq_of_ordA_one_eq_odd {q q' : ℕ} (hq : Odd q) (hq' : Odd q')
    (h : ordA 1 q = ordA 1 q') : q = q' := by
  have h1 := ordA_one_mul_two hq
  have h2 := ordA_one_mul_two hq'
  have h3 : q * (q ^ 2 - 1) = q' * (q' ^ 2 - 1) := by rw [← h1, ← h2, h]
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq.pos
  have hq1' : 1 ≤ q' ^ 2 := Nat.one_le_pow _ _ hq'.pos
  have h4 : (q : ℤ) * ((q : ℤ) ^ 2 - 1) = (q' : ℤ) * ((q' : ℤ) ^ 2 - 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h3
    simp only [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hq1', Nat.cast_pow,
      Nat.cast_one] at this
    exact this
  have hp : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hp' : (0 : ℤ) < q' := by exact_mod_cast hq'.pos
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · have hlt' : (q : ℤ) < q' := by exact_mod_cast hlt
    nlinarith [mul_pos (sub_pos.mpr hlt') (show (0 : ℤ) < q' ^ 2 + q * q' + q ^ 2 - 1 by
      nlinarith)]
  · exact heq
  · have hgt' : (q' : ℤ) < q := by exact_mod_cast hgt
    nlinarith [mul_pos (sub_pos.mpr hgt') (show (0 : ℤ) < q ^ 2 + q * q' + q' ^ 2 - 1 by
      nlinarith)]

end CFSG.OddStandard.SmallF3.HypA2

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
open Subgroup
open CFSG.Open
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem commutator_eq_self_of_equiv_alt8 {A : Subgroup X}
    (e : ↥A ≃* alternatingGroup (Fin 8)) : ⁅A, A⁆ = A := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by norm_num)
  have hq := isQuasisimple_of_equiv_alt8 e
  have hperf : commutator ↥A = ⊤ := hq.1
  have h2 : (commutator ↥A).map A.subtype = ⁅A, A⁆ := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  rw [← h2, hperf, Subgroup.map_top, Subgroup.range_subtype]

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

namespace CFSG.ComponentClassification.GSThmB.Catalog82A10

public theorem sq_dvd_ordA {q : ℕ} (hq : Odd q) : q ^ 2 ∣ Open.ordA 1 (q ^ 2) := by
  have hq2 : Odd (q ^ 2) := hq.pow
  have h1 := OddStandard.SmallF3.HypA2.ordA_one_mul_two hq2
  have hcop : Nat.Coprime (q ^ 2) 2 := Nat.coprime_two_right.mpr hq2
  exact hcop.dvd_of_dvd_mul_right ⟨_, h1⟩

end CFSG.ComponentClassification.GSThmB.Catalog82A10

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Open
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem eq_of_perfect_le {L L₀ N : Subgroup Γ} (hL₀ : Open.IsQuasisimple ↥L₀)
    (hperf : ⁅L, L⁆ = L) (hLne : L ≠ ⊥) (hLN : L ≤ N) (hNL₀ : N ≤ L₀)
    (hnorm : ∀ g ∈ L₀, ∀ x ∈ N, g * x * g⁻¹ ∈ N) : N = L₀ := by
  have hN' : (N.subgroupOf L₀).Normal :=
    ⟨fun x hx g => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      exact hnorm g g.2 x hx⟩
  rcases LocalAnalysis.GLTheoremB.MovingAround.Claims139.quasisimple_normal hL₀ hN' with h | h
  · refine le_antisymm hNL₀ fun x hx => ?_
    have : (⟨x, hx⟩ : ↥L₀) ∈ N.subgroupOf L₀ := h ▸ Subgroup.mem_top _
    exact this
  · exfalso
    apply hLne
    have hcomm : ⁅L, L⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      have hb' : (⟨b, hNL₀ (hLN hb)⟩ : ↥L₀) ∈ Subgroup.center ↥L₀ :=
        h (Subgroup.mem_subgroupOf.2 (hLN hb))
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 hb' ⟨a, hNL₀ (hLN ha)⟩)).symm
    rw [← hperf, hcomm]

end CFSG.CGT.Foote82.CaseIClimbAux

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_prime_card_not_quasisimple {X : Type*} [Group X] {p : ℕ} (hp : p.Prime)
    (h : Nat.card X = p) : ¬ CFSG.Open.IsQuasisimple X :=
  s16h_not_quasisimple_of_card_dvd_prime hp (by rw [h])

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.ComponentClassification.Quasisimple
open CFSG.Open

public theorem normal_le_center_of_ne_top {G : Type*} [Group G]
    (hquasisimple : IsQuasisimple G) (subgroup : Subgroup G) [subgroup.Normal]
    (hproper : subgroup ≠ ⊤) : subgroup ≤ Subgroup.center G :=
  (LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hquasisimple subgroup).resolve_right hproper

end CFSG.ComponentClassification.Quasisimple

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem not_le_centralizer_self_of_quasisimple {Q : Subgroup G}
    (hQ : CFSG.Open.IsQuasisimple Q) : ¬ Q ≤ centralizer (Q : Set G) := by
  intro h
  have hbot : ⁅Q, Q⁆ = ⊥ := (commutator_eq_bot_iff_le_centralizer).mpr h
  rw [AGLEmbedding.commutator_eq_self_of_open_isQuasisimple hQ] at hbot
  have : Subsingleton Q := by
    rw [hbot]
    infer_instance
  have hs := hQ.2
  have : Nontrivial (Q ⧸ center Q) := hs.toNontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Q ⧸ center Q)
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (by rw [Subsingleton.elim a' b'])

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd

namespace CFSG.LocalAnalysis.WeakClosure81.W183K3
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem quasi_exists_noncomm {L : Subgroup G} (hL : CFSG.Open.IsQuasisimple ↥L) :
    ∃ a ∈ L, ∃ b ∈ L, a * b ≠ b * a := by
  by_contra h
  push Not at h
  have hcomm : ⁅L, L⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    exact (h a ha b hb).symm
  have hbot : L = ⊥ := (AGLEmbedding.commutator_eq_self_of_open_isQuasisimple hL).symm.trans hcomm
  have : Nontrivial (↥L ⧸ Subgroup.center ↥L) := hL.2.toNontrivial
  have hsub : Subsingleton ↥L := hbot.symm ▸ (inferInstance : Subsingleton ↥(⊥ : Subgroup G))
  have hsubq : Subsingleton (↥L ⧸ Subgroup.center ↥L) :=
    (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).subsingleton
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥L ⧸ Subgroup.center ↥L)
  exact hab (Subsingleton.elim a b)

end CFSG.LocalAnalysis.WeakClosure81.W183K3

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209F4Aux

public theorem exists_ne_one_of_isQuasisimple {G : Type*} [Group G]
    (h : CFSG.Open.IsQuasisimple G) : ∃ g : G, g ≠ 1 := by
  obtain ⟨-, hs⟩ := h
  have := hs
  obtain ⟨q, hq⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, fun hg => hq (by rw [hg]; rfl)⟩

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209F4Aux

namespace CFSG.AGLEmbedding.AscEightFive
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.Ch4.J4KX.isSubnormal_sandwich {A B C : Subgroup G} (h : IsSubnormal A B) (hAC : A ≤ C)
    (hCB : C ≤ B) : IsSubnormal A C := by
  have := ComponentClassification.GSThmB.Eight2.Three.open_inf h C
  rwa [inf_eq_left.mpr hAC, inf_eq_right.mpr hCB] at this

end CFSG.AGLEmbedding.AscEightFive

namespace CFSG.HardMathSupport.Dickson.Bal207.D42Tri

public theorem center_eq_bot_of_isQuasisimple {Y : Type*} [Group Y] [IsSimpleGroup Y]
    (hq : CFSG.Open.IsQuasisimple Y) : Subgroup.center Y = ⊥ := by
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y)).resolve_right fun h => ?_
  have : Nontrivial (Y ⧸ Subgroup.center Y) := hq.2.toNontrivial
  obtain ⟨u, v, huv⟩ := exists_pair_ne (Y ⧸ Subgroup.center Y)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
  exact huv (QuotientGroup.eq.2 (by rw [h]; exact Subgroup.mem_top _))

end CFSG.HardMathSupport.Dickson.Bal207.D42Tri

namespace CFSG.LocalAnalysis.GLTheoremA.I142N
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem isSubnormal_map (f : G →* H) {A X : Subgroup G} (h : IsSubnormal A X) :
    IsSubnormal (A.map f) (X.map f) := by
  induction h with
  | refl => exact IsSubnormal.refl _
  | @step A' M X' hAM hn _ ih =>
    refine IsSubnormal.step (Subgroup.map_mono hAM) ?_ ih
    refine ⟨fun n hn' g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn' ⊢
    obtain ⟨x, hx, hxn⟩ := Subgroup.mem_map.1 hn'
    obtain ⟨m, hm, hmg⟩ := Subgroup.mem_map.1 g.2
    have hc : m * x * m⁻¹ ∈ A' := by
      have := hn.conj_mem (⟨x, hAM hx⟩ : M) (Subgroup.mem_subgroupOf.2 hx) ⟨m, hm⟩
      exact Subgroup.mem_subgroupOf.1 this
    refine Subgroup.mem_map.2 ⟨m * x * m⁻¹, hc, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hmg, ← hxn, map_mul, map_mul,
      map_inv]

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT

public theorem not_isComponentOf_of_solvable {G : Type} [Group G] {X L : Subgroup G}
    (hX : Group.IsSolvable ↥X) (hL : CFSG.Open.IsComponentOf L X) : False := by
  have := hX
  have hLs : Group.IsSolvable ↥L :=
    Group.isSolvable_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hL.1).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hL.1).surjective
  have : Group.IsPerfect ↥L := ⟨hL.2.2.1⟩
  have := hL.2.2.2
  have : Nontrivial ↥L := (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).nontrivial
  exact Group.IsPerfect.not_isSolvable (↥L) hLs

end CFSG.LocalAnalysis.GLTheoremA.HSubT

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KD4
open CFSG.Open
open scoped commutatorElement

public theorem isQuasisimple_of_simple_nonabelian {G : Type*} [Group G] [IsSimpleGroup G]
    (hna : ¬ ∀ x y : G, x * y = y * x) : CFSG.Open.IsQuasisimple G ∧ Subgroup.center G = ⊥ := by
  have hZ : Subgroup.center G = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · exact h
    · exact (hna fun x y => (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top y) x)).elim
  have hperf : commutator G = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · refine (hna fun x y => ?_).elim
      have h1 : ⁅x, y⁆ = 1 := by
        rw [← Subgroup.mem_bot, ← h]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rwa [commutatorElement_eq_one_iff_mul_comm] at h1
    · exact h
  have e : G ⧸ Subgroup.center G ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  exact ⟨⟨hperf, e.isSimpleGroup⟩, hZ⟩

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KD4

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {Y : Type*} [Group Y]

public theorem isSimpleGroup_of_center_eq_bot {L : Subgroup Y} (hL : IsComponentOf L ⊤)
    (hZ : Subgroup.center L = ⊥) : IsSimpleGroup L := by
  have : IsSimpleGroup (L ⧸ Subgroup.center L) := hL.2.2.2
  exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.AGLEmbedding

namespace CFSG.Fischer.Classification.Recognition
open CFSG.Open
open scoped commutatorElement Pointwise
variable {X : Type*} [Group X]

public theorem _root_.CFSG.RankThree.PartTwo.Sec20.SimsStep2053.isSubnormal_inf_normal {A B N : Subgroup X} (h : IsSubnormal A B) (hNB : N ≤ B)
    (hN : (N.subgroupOf B).Normal) : IsSubnormal (A ⊓ N) N := by
  induction h with
  | refl A =>
    rw [inf_eq_right.mpr hNB]
    exact IsSubnormal.refl _
  | step hAM hn _ ih =>
    refine IsSubnormal.step (inf_le_inf_right N hAM) ?_ (ih hNB hN)
    rw [Subgroup.normal_subgroupOf_iff hAM] at hn
    rw [Subgroup.normal_subgroupOf_iff (inf_le_inf_right N hAM)]
    intro x g hx hg
    exact ⟨hn x g hx.1 hg.1, N.mul_mem (N.mul_mem hg.2 hx.2) (N.inv_mem hg.2)⟩

end CFSG.Fischer.Classification.Recognition

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15
open CFSG.Open
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isSubnormal_inf_normal {A B N : Subgroup X} (h : IsSubnormal A B) (hNB : N ≤ B)
    (hN : (N.subgroupOf B).Normal) : IsSubnormal (A ⊓ N) N := by
  induction h with
  | refl A =>
    rw [inf_eq_right.mpr hNB]
    exact IsSubnormal.refl _
  | step hAM hn _ ih =>
    refine IsSubnormal.step (inf_le_inf_right N hAM) ?_ (ih hNB hN)
    rw [Subgroup.normal_subgroupOf_iff hAM] at hn
    rw [Subgroup.normal_subgroupOf_iff (inf_le_inf_right N hAM)]
    intro x g hx hg
    exact ⟨hn x g hx.1 hg.1, N.mul_mem (N.mul_mem hg.2 hx.2) (N.inv_mem hg.2)⟩

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15

namespace CFSG.GH74.GLS.TwoThin
open CFSG.Open (ordA ordSuzuki)

public theorem ordSuzuki_eight : ordSuzuki 8 = 29120 := by decide +kernel

end CFSG.GH74.GLS.TwoThin

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.OuterFourSeitz2

public theorem center_eq_bot_of_quasisimple {Y : Type} [Group Y] (hs : IsSimpleGroup Y)
    (hq : CFSG.Open.IsQuasisimple Y) : Subgroup.center Y = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
  · exact h
  · exfalso
    have hab : ∀ u v : Y, u * v = v * u := fun u v =>
      (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top v) u)
    have h1 : commutator Y = ⊥ := by
      rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
      intro u _ v _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hab u v
    have h2 := hq.1
    rw [h1] at h2
    obtain ⟨u, hu⟩ := exists_ne (1 : Y)
    exact hu (Subgroup.mem_bot.1 (h2 ▸ Subgroup.mem_top u))

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.OuterFourSeitz2

namespace CFSG.Quasithin.Vol2.Ch10.HeL
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem isSubnormal_sup {K T : Subgroup G} (hTK : T ≤ Subgroup.normalizer (K : Set G)) :
    IsSubnormal K (K ⊔ T) :=
  IsSubnormal.step le_sup_left
    ((Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le Subgroup.le_normalizer hTK))
    (IsSubnormal.refl _)

end CFSG.Quasithin.Vol2.Ch10.HeL

namespace CFSG.EvenSporadicStandard.Induction
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC6.N588.ordBC_two_eq (Q : ℕ) :
    ordBC 2 Q = Q ^ 4 * ((Q ^ 2 - 1) * (Q ^ 4 - 1)) / Nat.gcd 2 (Q - 1) := by
  unfold ordBC
  rw [show Finset.Icc 1 2 = {1, 2} by decide]
  simp [Finset.prod_insert]

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.Quasithin.H13.Sec1214
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {K : Subgroup G}

omit [Finite G] in
public theorem isSubnormal_sup_of_le_normalizer (hTK : T ≤ Subgroup.normalizer (K : Set G)) :
    IsSubnormal K (K ⊔ T) :=
  IsSubnormal.step le_sup_left
    ((Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le Subgroup.le_normalizer hTK))
    (IsSubnormal.refl _)

end CFSG.Quasithin.H13.Sec1214

namespace CFSG.ComponentClassification.RankTwoOddLie
open Subgroup
open scoped commutatorElement

public theorem mem_center_of_commutator_mem_center {K : Type*} [Group K]
    (hK : CFSG.Open.IsQuasisimple K) {x : K} (hx : ∀ k : K, x * k * x⁻¹ * k⁻¹ ∈ center K) :
    x ∈ center K := by
  have : IsSimpleGroup (K ⧸ center K) := hK.2
  have : Group.IsPerfect K := ⟨hK.1⟩
  have hperf : Group.IsPerfect (K ⧸ center K) :=
    Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective (center K))
  have hZ : center (K ⧸ center K) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (K ⧸ center K)) with h | h
    · exact h
    · exfalso
      have hab : _root_.commutator (K ⧸ center K) = ⊥ := by
        rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer, ← h]
        intro y _
        exact Subgroup.mem_centralizer_iff.mpr fun g hg => (Subgroup.mem_center_iff.mp hg y).symm
      rw [hperf.commutator_eq_top] at hab
      exact (bot_ne_top hab.symm)
  have hxZ : (QuotientGroup.mk x : K ⧸ center K) ∈ center (K ⧸ center K) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 := hx k
    rw [← QuotientGroup.eq_one_iff] at h1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1.symm
  rw [hZ, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hxZ
  exact hxZ

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

public theorem three_dvd_ordTwistedF4 (b : ℕ) : 3 ∣ CFSG.Open.ordTwistedF4 (2 ^ (2 * b + 1)) := by
  unfold CFSG.Open.ordTwistedF4
  have h : 3 ∣ (2 ^ (2 * b + 1)) ^ 4 - 1 := by
    have h15 : (16 - 1 : ℕ) ∣ 16 ^ (2 * b + 1) - 1 := Nat.sub_one_dvd_pow_sub_one 16 (2 * b + 1)
    have h16 : (2 ^ (2 * b + 1)) ^ 4 = 16 ^ (2 * b + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h16]
    exact (show (3 : ℕ) ∣ 16 - 1 by norm_num).trans h15
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _) _

end CFSG.RankThree.PartTwo.Sec4.Ronan148L

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup

public theorem isSimpleGroup_of_isQuasisimple {Q : Type*} [Group Q]
    (hQ : CFSG.Open.IsQuasisimple Q) (hZ : center Q = ⊥) : IsSimpleGroup Q := by
  have := hQ.2
  exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.LargeExtraspecial.S5
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem not_isSolvable_of_isQuasisimple {A : Subgroup X} (hA : CFSG.Open.IsQuasisimple A) :
    ¬ Group.IsSolvable A :=
  CFSG.ClassicalInvolution.not_isSolvable_of_open_isQuasisimple hA

end CFSG.LargeExtraspecial.S5

namespace CFSG.LocalAnalysis.GLTheoremA.KD264LieA4
open CFSG.Open
variable {G : Type} {G' : Type} [Group G] [Group G']

public theorem isSubnormal_map (φ : G ≃* G') {H K : Subgroup G}
    (h : CFSG.Open.IsSubnormal H K) :
    CFSG.Open.IsSubnormal (H.map φ.toMonoidHom) (K.map φ.toMonoidHom) := by
  induction h with
  | refl H => exact CFSG.Open.IsSubnormal.refl _
  | @step H M K hHM hnorm _ ih =>
    refine CFSG.Open.IsSubnormal.step (Subgroup.map_mono hHM) ?_ ih
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨x, hx, hxn⟩ := Subgroup.mem_map.mp hn
    obtain ⟨m, hm, hmg⟩ := Subgroup.mem_map.mp g.2
    have hxM : x ∈ M := hHM hx
    have h1 : (⟨m, hm⟩ : ↥M) * ⟨x, hxM⟩ * (⟨m, hm⟩ : ↥M)⁻¹ ∈ H.subgroupOf M :=
      hnorm.conj_mem ⟨x, hxM⟩ (Subgroup.mem_subgroupOf.mpr hx) ⟨m, hm⟩
    rw [Subgroup.mem_subgroupOf] at h1
    refine Subgroup.mem_map.mpr ⟨m * x * m⁻¹, by simpa using h1, ?_⟩
    have hmg' : φ m = (g : G') := hmg
    have hxn' : φ x = (n : G') := hxn
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      hmg', hxn']

end CFSG.LocalAnalysis.GLTheoremA.KD264LieA4

namespace CFSG.CGT.Foote82.BranchB

public theorem ne_bot_of_isQuasisimple {Γ : Type*} [Group Γ] {L : Subgroup Γ}
    (hq : CFSG.Open.IsQuasisimple ↥L) : L ≠ ⊥ := by
  intro hL
  have hs := hq.2
  have : Subsingleton ↥L := by
    rw [hL]
    infer_instance
  have hnt := hs.toNontrivial
  obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (congrArg _ (Subsingleton.elim a b))

end CFSG.CGT.Foote82.BranchB
