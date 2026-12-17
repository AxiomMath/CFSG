module

public import CFSG.RankThree.PartTwo.Sec4.Notation
public import CFSG.Assembly.LowTwoRankDefs
import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG

@[expose] def IsSLThreePiAt (X : Type) [Group X] (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K),
    (Nat.card K = q ∧ q % 3 = 1 ∧
        Nonempty (X ≃* CFSG.Assembly.LowTwoRank.StatedSL 3 K)) ∨
      (Nat.card K = q ^ 2 ∧ q % 3 = 2 ∧
        Nonempty (X ≃* CFSG.Assembly.LowTwoRank.StatedSU 3 q K))

@[expose] def IsSLThreePi (X : Type) [Group X] : Prop :=
  ∃ q : ℕ, IsSLThreePiAt X q

@[expose] def IsSLThreeEpsAt (X : Type) [Group X] (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K),
    (Nat.card K = q ∧ Nonempty (X ≃* CFSG.Assembly.LowTwoRank.StatedSL 3 K)) ∨
      (Nat.card K = q ^ 2 ∧ Nonempty (X ≃* CFSG.Assembly.LowTwoRank.StatedSU 3 q K))

@[expose] def IsTripleCover (X : Type*) [Group X] (Y : Type*) [Group Y] : Prop :=
  Nat.card (Subgroup.center X) = 3 ∧ Nonempty (X ⧸ Subgroup.center X ≃* Y)

theorem IsTripleCover.isExtOf {X Y : Type*} [Group X] [Group Y] (h : IsTripleCover X Y) :
    IsExtOf X Y (Multiplicative (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hcard, ⟨e⟩⟩ := h
  refine ⟨Subgroup.center X, inferInstance, ⟨mulEquivOfPrimeCardEq hcard ?_⟩, ⟨e⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem isTripleCover_iff_isExtOf {X Y : Type*} [Group X] [Group Y] (hX : IsQuasisimple X)
    (hY : Subgroup.center Y = ⊥) :
    IsTripleCover X Y ↔ IsExtOf X Y (Multiplicative (ZMod 3)) := by
  refine ⟨IsTripleCover.isExtOf, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨K, hKn, ⟨eK⟩, ⟨eQ⟩⟩
  have hK3 : Nat.card K = 3 := by
    rw [Nat.card_congr eK.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hKc : K ≤ Subgroup.center X := by
    rcases CFSG.LocalCores.quasisimple_normal_subgroups hX hKn with h | h
    · exfalso
      have hX3 : Nat.card X = 3 := by
        rw [← Subgroup.card_top (G := X), ← h, hK3]
      have hcyc : IsCyclic X := isCyclic_of_prime_card hX3
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hcomm : ∀ x y : X, x * y = y * x := fun x y => by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
        exact zpow_mul_comm g m n
      obtain ⟨a, b, hab⟩ := hX.2.2
      induction a using QuotientGroup.induction_on with
      | H x =>
        induction b using QuotientGroup.induction_on with
        | H y => exact hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm])
    · exact h
  have hcK : Subgroup.center X ≤ K := by
    have h1 : (Subgroup.center X).map (QuotientGroup.mk' K) ≤ Subgroup.center (X ⧸ K) :=
      Subgroup.map_center_le_center (QuotientGroup.mk'_surjective K)
    have h2 : Subgroup.center (X ⧸ K) = ⊥ := by
      rw [← Subgroup.map_center_eq eQ.symm, hY, Subgroup.map_bot]
    rw [h2, le_bot_iff, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
    exact h1
  have heq : Subgroup.center X = K := le_antisymm hcK hKc
  exact ⟨by rw [heq]; exact hK3, ⟨(QuotientGroup.quotientMulEquivOfEq heq).trans eQ⟩⟩

end CFSG.RankThree.PartTwo.Sec4

end

namespace CFSG.RankThree.PartTwo.Sec4.Item462AltProof

public theorem exists_isSLThreePiAt_pow {X : Type} [Group X] (h : IsSLThreePi X) :
    ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ IsSLThreePiAt X (p ^ f) := by
  obtain ⟨q, K, _, _, hK⟩ := h
  have := Fintype.ofFinite K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  set p := ringChar K
  have hcardK : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  have : Fact p.Prime := ⟨hp⟩
  rcases hK with ⟨hq, hq3, ⟨e⟩⟩ | ⟨hq, hq3, ⟨e⟩⟩
  · have hqn : q = p ^ (n : ℕ) := by rw [← hq, hcardK]
    subst hqn
    exact ⟨p, n, inferInstance, n.pos, K, inferInstance, inferInstance, Or.inl ⟨hq, hq3, ⟨e⟩⟩⟩
  · have hdvd : q ∣ p ^ (n : ℕ) := ⟨q, by rw [← hcardK, hq, sq]⟩
    obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hq3
      · exact h0
    exact ⟨p, m, inferInstance, hm1, K, inferInstance, inferInstance, Or.inr ⟨hq, hq3, ⟨e⟩⟩⟩

end CFSG.RankThree.PartTwo.Sec4.Item462AltProof

namespace CFSG.RankThree.PartTwo.Sec14.Res7DescFix

public theorem card_eq_of_isTripleCover_a6 {Q : Type*} [Group Q]
    (h : Sec4.IsTripleCover Q (alternatingGroup (Fin 6))) : Nat.card Q = 1080 := by
  obtain ⟨hZ, ⟨e⟩⟩ := h
  have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    simp [Nat.factorial]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q), hZ,
    Nat.card_congr e.toEquiv, hA6]

end CFSG.RankThree.PartTwo.Sec14.Res7DescFix

namespace CFSG.RankThree.PartTwo.KFacts.KS14

public theorem isTripleCover_congr {X X' Y : Type*} [Group X] [Group X'] [Group Y] (e : X ≃* X')
    (h : Sec4.IsTripleCover X Y) : Sec4.IsTripleCover X' Y := by
  obtain ⟨hcard, ⟨φ⟩⟩ := h
  have hc : (Subgroup.center X).map e.toMonoidHom = Subgroup.center X' :=
    Subgroup.map_center_eq e
  refine ⟨?_, ⟨(QuotientGroup.congr _ _ e hc).symm.trans φ⟩⟩
  rw [← hc, Subgroup.card_map_of_injective e.injective, hcard]

end CFSG.RankThree.PartTwo.KFacts.KS14

namespace CFSG.RankThree.PartTwo.Sec19.SimsC198

public theorem iso_isSLThreePi {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y')
    (h : Sec4.IsSLThreePi Y) : Sec4.IsSLThreePi Y' := by
  unfold Sec4.IsSLThreePi Sec4.IsSLThreePiAt at h ⊢
  obtain ⟨q, K, hK, hfin, hcase⟩ := h
  refine ⟨q, K, hK, hfin, ?_⟩
  rcases hcase with ⟨h1, h2, ⟨f⟩⟩ | ⟨h1, h2, ⟨f⟩⟩
  · exact Or.inl ⟨h1, h2, ⟨e.symm.trans f⟩⟩
  · exact Or.inr ⟨h1, h2, ⟨e.symm.trans f⟩⟩

end CFSG.RankThree.PartTwo.Sec19.SimsC198

namespace CFSG.RankThree.PartTwo.Sec13.Ronan138S

public theorem isTripleCover_of_mulEquiv {X X' Y : Type*} [Group X] [Group X'] [Group Y]
    (e : X ≃* X') (h : Sec4.IsTripleCover X' Y) : Sec4.IsTripleCover X Y := by
  obtain ⟨h3, ⟨f⟩⟩ := h
  have hc : (Subgroup.center X).map (e : X →* X') = Subgroup.center X' :=
    Subgroup.map_center_eq e
  refine ⟨?_, ⟨(QuotientGroup.congr _ _ e hc).trans f⟩⟩
  rw [← h3, ← hc, Subgroup.card_map_of_injective e.injective]

end CFSG.RankThree.PartTwo.Sec13.Ronan138S

namespace CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec13.RonanStep131b.s1gen_normalizer_le_quot (Y : Subgroup G) :
    Subgroup.normalizer (Y : Set G) ≤
      Subgroup.normalizer ((Sec4.thetaQuotCentralizer Y : Subgroup G) : Set G) := by
  intro g hg
  refine Subgroup.mem_normalizer_fintype fun x hx => ?_
  obtain ⟨x', hx', rfl⟩ := hx
  refine ⟨⟨g, hg⟩ * x' * (⟨g, hg⟩ : Subgroup.normalizer (Y : Set G))⁻¹, ?_, rfl⟩
  exact (MonoidHom.normal_ker _).conj_mem x' hx' ⟨g, hg⟩

end CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof

namespace CFSG.RankThree.PartTwo.Sec4.Res417

public theorem isSLThreePiAt_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {q : ℕ}
    (h : IsSLThreePiAt Y q) : IsSLThreePiAt X q := by
  obtain ⟨K, hK, hKf, h⟩ := h
  refine ⟨K, hK, hKf, ?_⟩
  rcases h with ⟨h1, h2, ⟨f⟩⟩ | ⟨h1, h2, ⟨f⟩⟩
  · exact Or.inl ⟨h1, h2, ⟨e.trans f⟩⟩
  · exact Or.inr ⟨h1, h2, ⟨e.trans f⟩⟩

end CFSG.RankThree.PartTwo.Sec4.Res417

namespace CFSG.RankThree.PartTwo.Sec21.Item2113Proof

public theorem card_of_isTripleCover {X Y : Type*} [Group X] [Group Y] (h : Sec4.IsTripleCover X Y) :
    Nat.card X = Nat.card Y * 3 := by
  obtain ⟨h3, ⟨e⟩⟩ := h
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X), h3,
    Nat.card_congr e.toEquiv]

end CFSG.RankThree.PartTwo.Sec21.Item2113Proof

namespace CFSG.RankThree.PartTwo.KFacts

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.card_of_isTripleCover {X Y : Type*} [Group X] [Group Y] [Finite X]
    (h : Sec4.IsTripleCover X Y) : Nat.card X = 3 * Nat.card Y := by
  obtain ⟨hZ, ⟨e⟩⟩ := h
  rw [← hZ, ← Nat.card_congr e.toEquiv, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X))

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.RankThree.PartTwo.Sec21.Item21LateProof

public theorem card_of_isTripleCover {X Y : Type*} [Group X] [Group Y] (h : Sec4.IsTripleCover X Y) :
    Nat.card X = 3 * Nat.card Y := by
  obtain ⟨h3, ⟨e⟩⟩ := h
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X), h3,
    Nat.card_congr e.toEquiv, mul_comm]

end CFSG.RankThree.PartTwo.Sec21.Item21LateProof

namespace CFSG.RankThree.PartTwo.Sec12

public theorem isSLThreePiAt_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {q : ℕ}
    (hX : Sec4.IsSLThreePiAt X q) : Sec4.IsSLThreePiAt Y q := by
  obtain ⟨K, hK, hKf, h1 | h1⟩ := hX
  · obtain ⟨hq, hq3, ⟨f⟩⟩ := h1
    exact ⟨K, hK, hKf, Or.inl ⟨hq, hq3, ⟨e.symm.trans f⟩⟩⟩
  · obtain ⟨hq, hq3, ⟨f⟩⟩ := h1
    exact ⟨K, hK, hKf, Or.inr ⟨hq, hq3, ⟨e.symm.trans f⟩⟩⟩

end CFSG.RankThree.PartTwo.Sec12
