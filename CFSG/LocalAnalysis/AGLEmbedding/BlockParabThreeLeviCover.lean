module

public import CFSG.RankThree.PerfectCover.HopfFormula
public import CFSG.GH74.Generic.GKFCover
public import CFSG.Open.GriessAllModelsStatement
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.PrimeComplementCore
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanParabPrimeAbstract
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.AGLEmbedding

open CFSG.RankThree.PerfectCover CFSG.RankThreeCoreUniqueness.Helpers

section Quasisimple

variable {Y : Type} [Group Y]

end Quasisimple

section ThreeCover

variable {Y : Type} [Group Y]

@[expose] noncomputable def quotCenterOfLeCenter {O : Subgroup Y} [O.Normal]
    (hO : O ≤ Subgroup.center Y) : Y ⧸ O →* Y ⧸ Subgroup.center Y :=
  QuotientGroup.map O (Subgroup.center Y) (MonoidHom.id Y) hO

variable {O : Subgroup Y} [O.Normal] (hO : O ≤ Subgroup.center Y)

theorem quotCenterOfLeCenter_mk (y : Y) :
    quotCenterOfLeCenter hO (QuotientGroup.mk y) = QuotientGroup.mk y :=
  rfl

theorem quotCenterOfLeCenter_surjective : Function.Surjective (quotCenterOfLeCenter hO) := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk y, rfl⟩

theorem quotCenterOfLeCenter_comp :
    (quotCenterOfLeCenter hO).comp (QuotientGroup.mk' O) = QuotientGroup.mk' (Subgroup.center Y) :=
  MonoidHom.ext fun _ => rfl

theorem mk_mem_ker_quotCenterOfLeCenter (y : Y) :
    (QuotientGroup.mk y : Y ⧸ O) ∈ (quotCenterOfLeCenter hO).ker ↔ y ∈ Subgroup.center Y := by
  rw [MonoidHom.mem_ker, quotCenterOfLeCenter_mk, QuotientGroup.eq_one_iff]

theorem ker_quotCenterOfLeCenter_le_center :
    (quotCenterOfLeCenter hO).ker ≤ Subgroup.center (Y ⧸ O) := by
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mk_mem_ker_quotCenterOfLeCenter] at hx
  rw [Subgroup.mem_center_iff]
  intro w
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.1 hx w]

theorem isPGroup_ker_quotCenterOfLeCenter [Finite Y]
    (hO : primeComplementCore (G := Y) 3 ≤ Subgroup.center Y) :
    IsPGroup 3 (quotCenterOfLeCenter hO).ker := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have hy := (mk_mem_ker_quotCenterOfLeCenter hO y).1 hx
  set a := (orderOf y).factorization 3 with ha
  set y' := y ^ 3 ^ a with hy'
  have hy'c : y' ∈ Subgroup.center Y := Subgroup.pow_mem _ hy _
  have hcop : Nat.Coprime 3 (Nat.card (Subgroup.zpowers y')) := by
    rw [Nat.card_zpowers, hy', orderOf_pow' y (pow_ne_zero a (by norm_num)),
      Nat.gcd_eq_right (Nat.ordProj_dvd _ _)]
    exact Nat.coprime_ordCompl Nat.prime_three (orderOf_pos y).ne'
  have hnorm : (Subgroup.zpowers y').Normal := by
    refine ⟨fun z hz g => ?_⟩
    have hzc : z ∈ Subgroup.center Y := (Subgroup.zpowers_le.2 hy'c) hz
    rw [Subgroup.mem_center_iff.1 hzc g, mul_inv_cancel_right]
    exact hz
  have hle := normal_coprime_le_primeComplementCore 3 _ hnorm hcop
  refine ⟨a, Subtype.ext ?_⟩
  change (QuotientGroup.mk y : Y ⧸ primeComplementCore (G := Y) 3) ^ 3 ^ a = 1
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hle (Subgroup.mem_zpowers y')

end ThreeCover

section Multiplier

open CFSG.Blueprint.Multiplier CFSG.Assembly.LowTwoRank

theorem card_hopfMultiplier_of_statedClassicalModel (hGA : CFSG.Open.GriessAllModelsStatement)
    {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ} (hc : StatedClassicalModel X t n p f) :
    Nat.card (hopfMultiplier X) = (genericOrders t n p f).1 * (genericOrders t n p f).2 *
      ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  obtain ⟨-, ⟨g⟩⟩ := hGA X t n p f ⟨hc.1, Or.inl hc⟩
  rw [← Nat.card_congr (hopfMultiplierEquivGriess X).toEquiv, Nat.card_congr g.toEquiv]
  simp only [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem coprime_three_card_hopfMultiplier_of_model_two (hGA : CFSG.Open.GriessAllModelsStatement)
    {X : Type} [Group X] {t : StatedLieTag} {n : ℕ} (hc : StatedClassicalModel X t n 2 1)
    (ht : t = .PSL ∨ t = .PSp ∨ t = .POmegaPlus ∨ t = .POmegaMinus) :
    Nat.Coprime 3 (Nat.card (hopfMultiplier X)) := by
  rw [card_hopfMultiplier_of_statedClassicalModel hGA hc]
  have hg : (genericOrders t n 2 1).1 * (genericOrders t n 2 1).2 ∣ 4 := by
    rcases ht with rfl | rfl | rfl | rfl <;> simp [genericOrders, Nat.gcd_dvd_left]
  have he : (exceptionalOrders t n 2 1).1 * (exceptionalOrders t n 2 1).2 ∣ 16 := by
    unfold exceptionalOrders
    split <;> first | omega | norm_num
  exact Nat.Coprime.coprime_dvd_right (Nat.mul_dvd_mul hg he) (by norm_num)

theorem card_hopfMultiplier_of_model_psu_two (hGA : CFSG.Open.GriessAllModelsStatement)
    {X : Type} [Group X] {n : ℕ} (hc : StatedClassicalModel X .PSU n 2 1) :
    ∃ e : ℕ, e ∣ 16 ∧ Nat.card (hopfMultiplier X) = Nat.gcd n 3 * e := by
  refine ⟨(exceptionalOrders .PSU n 2 1).1 * (exceptionalOrders .PSU n 2 1).2, ?_, ?_⟩
  · unfold exceptionalOrders
    split <;> first | omega | norm_num
  · rw [card_hopfMultiplier_of_statedClassicalModel hGA hc]
    simp [genericOrders]

theorem ker_eq_bot_of_coprime_hopfMultiplier {E X : Type} [Group E] [Group X] [Finite E]
    (hE : Group.IsPerfect E) (p : E →* X) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center E) (h3 : IsPGroup 3 p.ker)
    (hM : Nat.Coprime 3 (Nat.card (hopfMultiplier X))) : p.ker = ⊥ := by
  have hdvd := CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier hE p hp hk
  obtain ⟨k, hk3⟩ := h3.exists_card_eq
  apply Subgroup.eq_bot_of_card_eq
  rw [hk3] at hdvd ⊢
  rcases k with _ | k
  · rfl
  · exact absurd ((dvd_pow_self 3 (Nat.succ_ne_zero k)).trans hdvd)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hM)

end Multiplier

end CFSG.AGLEmbedding
