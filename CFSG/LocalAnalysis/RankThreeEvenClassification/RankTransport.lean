module

public import CFSG.LocalAnalysis.RankThreeEvenClassification.Helpers
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.Shared.LocalAnalysis.SectionRank.PRank

public section

open CFSG.Open

namespace CFSG.RankThreeEvenClassification.Helpers

universe u v

theorem isElemAbelian_map {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] (prime : ℕ) (homomorphism : G →* otherGroup)
    (elementary : Subgroup G) (hab : IsElemAbelian prime elementary) :
    IsElemAbelian prime (elementary.map homomorphism) := CFSG.Open.IsElemAbelian.map hab _

theorem pRank_le_map_of_injective {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] [Finite G] [Finite otherGroup]
    (prime : ℕ) (hprime : prime.Prime) (homomorphism : G →* otherGroup)
    (hinjective : Function.Injective homomorphism) (subgroup : Subgroup G) :
    pRank prime subgroup ≤ pRank prime (subgroup.map homomorphism) := by
  obtain ⟨elementary, hle, hab, hcard⟩ := PreuniquenessRankFour.Helpers.pRank_attained prime hprime subgroup
  apply le_csSup (PreuniquenessRankFour.Helpers.pRank_bddAbove prime hprime (subgroup.map homomorphism))
  refine ⟨elementary.map homomorphism, Subgroup.map_mono hle,
    isElemAbelian_map prime homomorphism elementary hab, ?_⟩
  exact (Subgroup.card_map_of_injective hinjective).trans hcard

theorem pRank_map_equiv {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] [Finite G] [Finite otherGroup]
    (prime : ℕ) (hprime : prime.Prime) (equivalence : G ≃* otherGroup)
    (subgroup : Subgroup G) :
    pRank prime (subgroup.map equivalence.toMonoidHom) = pRank prime subgroup := by
  apply le_antisymm
  · have hle := pRank_le_map_of_injective prime hprime equivalence.symm.toMonoidHom
      equivalence.symm.injective (subgroup.map equivalence.toMonoidHom)
    have hcomposition : equivalence.symm.toMonoidHom.comp equivalence.toMonoidHom =
        MonoidHom.id G := by
      ext element
      exact equivalence.symm_apply_apply element
    simpa only [Subgroup.map_map, hcomposition, Subgroup.map_id] using hle
  · exact pRank_le_map_of_injective prime hprime equivalence.toMonoidHom
      equivalence.injective subgroup

theorem pRank_subgroupOf {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (smaller larger : Subgroup G)
    (hle : smaller ≤ larger) : pRank prime (smaller.subgroupOf larger) = pRank prime smaller := by
  apply le_antisymm
  · have hmap := pRank_le_map_of_injective prime hprime larger.subtype
      larger.subtype_injective (smaller.subgroupOf larger)
    simpa only [Subgroup.map_subgroupOf_eq_of_le hle] using hmap
  · obtain ⟨elementary, helementary, hab, hcard⟩ := PreuniquenessRankFour.Helpers.pRank_attained prime hprime smaller
    have hrestriction := helementary.trans hle
    apply le_csSup (PreuniquenessRankFour.Helpers.pRank_bddAbove prime hprime (smaller.subgroupOf larger))
    refine ⟨elementary.subgroupOf larger, ?_, ?_, ?_⟩
    · intro element hmem
      exact helementary hmem
    · constructor
      · refine ⟨⟨?_⟩⟩
        intro first second
        apply Subtype.ext
        apply Subtype.ext
        change ((first : larger) : G) * ((second : larger) : G) =
          ((second : larger) : G) * ((first : larger) : G)
        exact congrArg (fun element : elementary => (element : G))
          (isMulCommutative_iff.mp hab.1 (⟨(first : larger), first.property⟩ : elementary)
            (⟨(second : larger), second.property⟩ : elementary))
      · intro element hmem
        apply Subtype.ext
        exact hab.2 element hmem
    · exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hrestriction).toEquiv).trans hcard

theorem pRank_top_subgroup {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (subgroup : Subgroup G) :
    pRank prime (⊤ : Subgroup subgroup) = pRank prime subgroup := by
  have hrestriction := pRank_subgroupOf prime hprime subgroup subgroup le_rfl
  simpa only [Subgroup.subgroupOf_self] using hrestriction

theorem pRank_eq_of_subgroup_equiv {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] [Finite G] [Finite otherGroup]
    (prime : ℕ) (hprime : prime.Prime) (subgroup : Subgroup G)
    (otherSubgroup : Subgroup otherGroup) (equivalence : subgroup ≃* otherSubgroup) :
    pRank prime subgroup = pRank prime otherSubgroup := by
  have hmap := pRank_map_equiv prime hprime equivalence (⊤ : Subgroup subgroup)
  simpa only [Subgroup.map_top_of_surjective equivalence.toMonoidHom equivalence.surjective,
    pRank_top_subgroup prime hprime] using hmap.symm

theorem pRank_eq_sylow {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (sylow : Sylow prime G) :
    pRank prime (sylow : Subgroup G) = pRank prime (⊤ : Subgroup G) := by
  have : Fact prime.Prime := ⟨hprime⟩
  apply le_antisymm (pRank_mono prime hprime le_top)
  obtain ⟨elementary, _, hab, hcard⟩ := PreuniquenessRankFour.Helpers.pRank_attained prime hprime (⊤ : Subgroup G)
  obtain ⟨otherSylow, hle⟩ := (IsPGroup.of_card hcard).exists_le_sylow
  have hrank : pRank prime (⊤ : Subgroup G) ≤ pRank prime (otherSylow : Subgroup G) := by
    apply le_csSup (PreuniquenessRankFour.Helpers.pRank_bddAbove prime hprime (otherSylow : Subgroup G))
    exact ⟨elementary, hle, hab, hcard⟩
  exact hrank.trans (le_of_eq (pRank_eq_of_subgroup_equiv prime hprime
    (otherSylow : Subgroup G) (sylow : Subgroup G) (otherSylow.equiv sylow)))

theorem pRank_le_sylow {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (sylow : Sylow prime G)
    (subgroup : Subgroup G) : pRank prime subgroup ≤ pRank prime (sylow : Subgroup G) := by
  rw [pRank_eq_sylow prime hprime sylow]
  exact pRank_mono prime hprime le_top

end CFSG.RankThreeEvenClassification.Helpers

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1116.card_eq_pow_pRank' {p : ℕ} (hp : p.Prime) {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian p E) : Nat.card E = p ^ CFSG.Open.pRank p E := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (CFSG.Open.IsElemAbelian.isPGroup hE)
  have hbound : ∀ k ∈ {k | ∃ F : Subgroup G, F ≤ E ∧ CFSG.Open.IsElemAbelian p F ∧
      Nat.card F = p ^ k}, k ≤ n := by
    rintro k ⟨F, hFE, -, hF⟩
    have h1 : Nat.card F ≤ Nat.card E := Subgroup.card_le_of_le hFE
    rw [hF, hn] at h1
    exact (pow_le_pow_iff_right₀ hp.one_lt).1 h1
  have hpR : CFSG.Open.pRank p E = n := by
    apply le_antisymm
    · unfold CFSG.Open.pRank
      exact csSup_le' hbound
    · unfold CFSG.Open.pRank
      exact le_csSup ⟨n, hbound⟩ ⟨E, le_rfl, hE, hn⟩
  rw [hpR, hn]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux

namespace CFSG.HardMathSupport.Solomon.Coordinator

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711d
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {X : Type} [Group X] [Finite X] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.pRank_eq_two_of_isElemAbelian (hp : p.Prime) {D : Subgroup X} (hD : IsElemAbelian p D)
    (hc : Nat.card D = p ^ 2) : CFSG.Open.pRank p D = 2 := by
  have h := Claims1116.card_eq_pow_pRank' hp hD
  rw [hc] at h
  exact (Nat.pow_right_injective hp.two_le h).symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711d

namespace CFSG.Quasithin.Vol2.Ch11.O10
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem isElemAbelian_map_hom {H : Type*} [Group H] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (f : G →* H) : IsElemAbelian p (E.map f) :=
  CFSG.Open.IsElemAbelian.map hE _

end CFSG.Quasithin.Vol2.Ch11.O10

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
open scoped commutatorElement

public theorem isElemAbelian_subgroupOf {Y : Type*} [Group Y] {p : ℕ} {H K : Subgroup Y}
    (hE : IsElemAbelian p H) : IsElemAbelian p (H.subgroupOf K) :=
  CFSG.Open.IsElemAbelian.subgroupOf hE K

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.H.ZTrans
open CFSG.Open

public theorem isElemAbelian_map_hom {G G' : Type*} [Group G] [Group G'] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (f : G →* G') : IsElemAbelian p (E.map f) :=
  CFSG.Open.IsElemAbelian.map hE _

end CFSG.Quasithin.H.ZTrans
