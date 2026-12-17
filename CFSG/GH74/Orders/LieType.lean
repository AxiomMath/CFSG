module

public import CFSG.ClassicalInvolution.Orders.Classical
public import CFSG.ClassicalInvolution.Orders.Twisted
public import CFSG.ClassicalInvolution.Orders.Ree
public import CFSG.LieType.Ree.SuzukiOrder

public section

namespace CFSG.GH74

open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.Open (ordA ordTwistedA ordBC ordG2 ordTrialityD4 ordRee ordSuzuki)

theorem card_of_lieModel_PSL {G : Type} [Group G] {n p f : ℕ} (hn : n ≠ 0)
    (h : LieModel G .PSL n p f) : Nat.card G = ordA (n - 1) (p ^ f) := by
  obtain ⟨⟨-, -, hn2, -, -⟩, K, _, _, hK, ⟨e⟩⟩ := LieModel.statedClassicalModel_of_ne_zero hn h
  rw [Nat.card_congr e.toEquiv, CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL (by omega),
    hK, ordA, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n]

theorem card_of_lieModel_PSU {G : Type} [Group G] {n p f : ℕ} (hn : n ≠ 0) (hp2 : p ≠ 2)
    (h : LieModel G .PSU n p f) : Nat.card G = ordTwistedA (n - 1) (p ^ f) :=
  (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2
    (LieModel.statedClassicalModel_of_ne_zero hn h)).2.1 rfl

theorem card_of_lieModel_PSp {G : Type} [Group G] {n p f : ℕ} (hn : n ≠ 0) (hp2 : p ≠ 2)
    (h : LieModel G .PSp n p f) : Nat.card G = ordBC n (p ^ f) :=
  (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2
    (LieModel.statedClassicalModel_of_ne_zero hn h)).2.2.1 rfl

theorem card_of_lieModel_G2
    {G : Type} [Group G] {n p f : ℕ} (hp2 : p ≠ 2)
    (h : LieModel G .G2 n p f) : Nat.card G = ordG2 (p ^ f) :=
  CFSG.ClassicalInvolution.card_chevalleyExceptionalModel_of_ne_two (t := .G2) hp2
    (ComponentClassification.HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)

theorem card_of_lieModel_trialityD4
    {G : Type} [Group G] {n p f : ℕ} (hp2 : p ≠ 2)
    (h : LieModel G .trialityD4 n p f) : Nat.card G = ordTrialityD4 (p ^ f) :=
  CFSG.ClassicalInvolution.card_chevalleyExceptionalModel_of_ne_two (t := .trialityD4) hp2
    (ComponentClassification.HarrisLit.T1.F3FG.lieModel_exceptional (by decide) h)

theorem card_of_lieModel_twistedG2
    {G : Type} [Group G] {f : ℕ}
    (h : LieModel G .twistedG2 0 3 f) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.card G = ordRee (3 ^ (2 * k + 1)) := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · obtain ⟨-, k, hk, hfk, hcard⟩ := CFSG.ClassicalInvolution.card_of_reeTitsModel_twistedG2 h
    exact ⟨k, hk, by rw [hcard, hfk]⟩
  · exact absurd h (by decide)

theorem card_of_suzukiModel
    {G : Type} [Group G] {p f : ℕ} (h : SuzukiModel G p f) :
    p = 2 ∧ ∃ a : ℕ, 1 ≤ a ∧ f = 2 * a + 1 ∧ Nat.card G = ordSuzuki (2 ^ f) := by
  obtain ⟨hp, a, ha, K, _, _, hf, hK, ⟨e⟩⟩ := h
  refine ⟨hp, a, ha, hf, ?_⟩
  have hK' : Nat.card K = 2 ^ (2 * a + 1) := by rw [hK, hf]
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hK', hf, ordSuzuki]
  exact Nat.mul_right_comm _ _ _

theorem card_of_lieModel_twistedB2
    {G : Type} [Group G] (h : LieModel G .twistedB2 0 2 3) :
    Nat.card G = ordSuzuki 8 := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · obtain ⟨-, -, -, -, hcard⟩ := card_of_suzukiModel h
    exact hcard

end CFSG.GH74

end

namespace CFSG.ComponentClassification.SolMax.FiveCat

public theorem card_L3_4 {S : Type} [Group S] (h : Blueprint.LieModel S .PSL 3 2 2) :
    Nat.card S = 20160 :=
  (CFSG.GH74.card_of_lieModel_PSL (by norm_num) h).trans (by decide)

end CFSG.ComponentClassification.SolMax.FiveCat

namespace CFSG.ComponentClassification.GSThmB.X11

end CFSG.ComponentClassification.GSThmB.X11

namespace CFSG.ComponentClassification.SolMax.FiveCat

public theorem card_L2_16 {S : Type} [Group S] (h : Blueprint.LieModel S .PSL 2 2 4) :
    Nat.card S = 4080 :=
  (CFSG.GH74.card_of_lieModel_PSL (by norm_num) h).trans (by decide)

end CFSG.ComponentClassification.SolMax.FiveCat

namespace CFSG.ComponentClassification.GSThmB.Catalog7Std.Om8

public theorem pow_eq_of_lieModel_psl_two {X : Type} [Group X] {p f p' f' : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp' : p'.Prime) (hp2' : p' ≠ 2) (h1 : Blueprint.LieModel X .PSL 2 p f)
    (h2 : Blueprint.LieModel X .PSL 2 p' f') : p ^ f = p' ^ f' := by
  have c1 := GH74.card_of_lieModel_PSL (by norm_num) h1
  have c2 := GH74.card_of_lieModel_PSL (by norm_num) h2
  exact eq_of_ordA_one_eq_odd (hp.odd_of_ne_two hp2).pow (hp'.odd_of_ne_two hp2').pow
    (c1.symm.trans c2)

end CFSG.ComponentClassification.GSThmB.Catalog7Std.Om8

namespace CFSG.OddStandard.SmallF3.HypA2Leaves
open CFSG.Blueprint

public theorem false_of_card {S : Type} [Group S]
    (hC : Nat.card S ∈ ({60, 168, 6048} : Finset ℕ) ∨ LieModel S .PSL 2 3 2 ∨
      LieModel S .PSp 2 3 1) {c : ℕ} (hc : Nat.card S = c)
    (hne : c ∉ ({60, 168, 6048, 360, 25920} : Finset ℕ)) : False := by
  rcases hC with h | h | h
  · exact hne (by rw [← hc]; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega)
  · have h1 := GH74.card_of_lieModel_PSL (G := S) (n := 2) (p := 3) (f := 2) (by norm_num) h
    have h2 : Nat.card S = 360 := by rw [h1]; decide
    exact hne (by rw [← hc, h2]; decide)
  · have h1 := GH74.card_of_lieModel_PSp (G := S) (n := 2) (p := 3) (f := 1) (by norm_num)
      (by norm_num) h
    have h2 : Nat.card S = 25920 := by rw [h1]; decide
    exact hne (by rw [← hc, h2]; decide)

end CFSG.OddStandard.SmallF3.HypA2Leaves
