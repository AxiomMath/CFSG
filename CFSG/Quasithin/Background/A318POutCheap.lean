module

public import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingOutsideSix
public import CFSG.Adapters.LinearFieldTransport
public import CFSG.Timmesfeld.RankOne.SL2
public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19IdRank
public import CFSG.Sporadic.Schreier.TitsOuter
import CFSG.Shared.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

namespace A318P

theorem not_dvd_of_le_two {n p : ℕ} (hn : 0 < n) (hn2 : n ≤ 2) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ n := by
  intro h
  have := Nat.le_of_dvd hn h
  have := hp.two_le
  omega

theorem not_dvd_outer_of_card_le_two {T : Type} [Group T] [Finite T]
    (h : Nat.card (Outer T) ≤ 2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (Outer T) := by
  have := LocalAnalysis.UniquenessCase.UC22.uc22p22g_finite_outer T
  exact not_dvd_of_le_two Nat.card_pos h hp hp2


theorem not_dvd_outer_of_carrier {s : TauCeti.SporadicName} {S : Type} [Group S] [Finite S]
    (e : S ≃* NativeSporadic.Carrier s) (h : Nat.card (Outer (NativeSporadic.Carrier s)) ≤ 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ Nat.card (Outer S) := by
  have := Finite.of_equiv S e.toEquiv
  have hc : Nat.card (Outer S) = Nat.card (Outer (NativeSporadic.Carrier s)) :=
    Nat.card_congr (equivalence e).toEquiv
  rw [hc]
  exact not_dvd_outer_of_card_le_two h hp hp2

theorem not_dvd_outer_alternating {S : Type} [Group S] {n : ℕ} (hn : n = 5 ∨ 7 ≤ n)
    (e : S ≃* alternatingGroup (Fin n)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (Outer S) := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h.trans
    (CFSG.ComponentClassification.CatalogueSchreierAlternating.outer_card_dvd_two_of_equiv_outside_six
      hn e)))

theorem not_dvd_outer_psl_two_odd {S : Type} [Group S] {r f : ℕ} (hf : f = 1 ∨ f = 2)
    (hm : StatedClassicalModel S .PSL 2 r f) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (Outer S) := by
  intro h
  have h1 := h.trans (outer_card_dvd_of_psl_two hm)
  have h2 : f * Nat.gcd 2 (r ^ f - 1) ∣ 4 := by
    have : f * Nat.gcd 2 (r ^ f - 1) ∣ f * 2 := Nat.mul_dvd_mul_left f (Nat.gcd_dvd_left 2 _)
    refine this.trans ?_
    rcases hf with rfl | rfl <;> decide
  have h3 := h1.trans h2
  have h4 : p ∣ 2 ^ 2 := by simpa using h3
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4))

theorem pRank_le_one_psl_two_even {S : Type} [Group S] [Finite S] {f : ℕ} (hf : 2 ≤ f)
    (hm : StatedClassicalModel S .PSL 2 2 f) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.Open.pRank p (⊤ : Subgroup S) ≤ 1 := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact p.Prime := ⟨hp⟩
  let e' : S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f) :=
    e.trans (CFSG.ClassicalModels.statedLinearModelEquivGaloisPSL K 2 2 f (by omega) hK)
  have : Finite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f)) :=
    Finite.of_equiv S e'.toEquiv
  rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt e']
  exact LocalAnalysis.RankFourTheoremC.pRank_le_one_of_sylow_isCyclic hp
    (fun R => CFSG.Timmesfeld.RankOne.isCyclic_sylow_psl2 hf p hp2 R)

theorem not_dvd_outer_tits
    {S : Type} [Group S] [Finite S] (hm : ReeTitsModel S .Tits 2 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ Nat.card (Outer S) := by
  have := LocalAnalysis.UniquenessCase.UC22.uc22p22g_finite_outer S
  exact LieType.CentralExt.not_dvd_card_of_isPGroup_two
    (CFSG.Sporadic.Schreier.Tits.AT_Tits_model_Schreier S 2 1 hm).1 hp hp2

end A318P

end CFSG.Quasithin
