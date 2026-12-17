module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

public theorem exists_pRank (hp : 1 < p) (H : Subgroup G) :
    ∃ E : Subgroup G, E ≤ H ∧ Open.IsElemAbelian p E ∧ Nat.card E = p ^ Open.pRank p H :=
  CFSG.SectionRank.exists_pRank hp H

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG.PreuniquenessRankFour.Helpers
open CFSG.Open
open CFSG.Open
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem pRank_attained (p : ℕ) (hp : p.Prime) (H : Subgroup G) :
    ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ pRank p H :=
  CFSG.SectionRank.exists_pRank hp.one_lt H

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

public theorem pRank_mono (hp : 1 < p) {H K : Subgroup G} (h : H ≤ K) :
    Open.pRank p H ≤ Open.pRank p K := CFSG.SectionRank.pRank_mono hp h

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG.ComponentClassification.TwoRankTransport
open CFSG.Open

public theorem witness {G : Type*} [Group G] [Finite G] (subgroup : Subgroup G) :
    ∃ elementary : Subgroup G, elementary ≤ subgroup ∧ IsElemAbelian 2 elementary ∧
      Nat.card elementary = 2 ^ pRank 2 subgroup :=
  CFSG.SectionRank.exists_pRank one_lt_two subgroup

end CFSG.ComponentClassification.TwoRankTransport

namespace CFSG.ComponentClassification.TwoRankTransport
open CFSG.Open

public theorem mono {G : Type*} [Group G] [Finite G] {first second : Subgroup G}
    (hle : first ≤ second) : pRank 2 first ≤ pRank 2 second :=
  CFSG.SectionRank.pRank_mono one_lt_two hle

end CFSG.ComponentClassification.TwoRankTransport

namespace CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

public theorem le_pRank {p : ℕ} (hp : p.Prime) {H E : Subgroup G} (hEH : E ≤ H)
    (hE : IsElemAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ pRank p H :=
  CFSG.SectionRank.le_pRank hp.one_lt hEH hE hk

end CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {M : Type*} [Group M] [Finite M] {p : ℕ}

public theorem le_pRank_of (hp : p.Prime) {H E : Subgroup M} {k : ℕ} (hEH : E ≤ H)
    (hE : IsElemAbelian p E) (hk : Nat.card E = p ^ k) : k ≤ CFSG.Open.pRank p H :=
  CFSG.SectionRank.le_pRank hp.one_lt hEH hE hk

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {M : Type*} [Group M] [Finite M] {p : ℕ}

public theorem _root_.CFSG.GH74.E2.assembly_pRank_attained (hp : p.Prime) (H : Subgroup M) :
    ∃ E : Subgroup M, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ CFSG.Open.pRank p H :=
  CFSG.SectionRank.exists_pRank hp.one_lt H

end CFSG.HardMathSupport.Solomon.Proving
