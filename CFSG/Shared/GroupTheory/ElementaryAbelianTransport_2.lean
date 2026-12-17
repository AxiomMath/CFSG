module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.QuasithinUnique.Setup.Campbell
open Subgroup
variable {G : Type*} [Group G]

public theorem isElemAbelian_map {A : Subgroup G} (hA : CFSG.Open.IsElemAbelian 2 A) {H : Type*} [Group H]
    (f : G →* H) : CFSG.Open.IsElemAbelian 2 (A.map f) := CFSG.Open.IsElemAbelian.map hA _

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem c25_isElemAbelian_map {H : Type*} [Group H] (f : G →* H) {E : Subgroup G}
    (hE : IsElemAbelian 3 E) : IsElemAbelian 3 (E.map f) := CFSG.Open.IsElemAbelian.map hE _

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem c25_isElemAbelian_subgroupOf {E : Subgroup G} (N : Subgroup G) (hE : IsElemAbelian 3 E) :
    IsElemAbelian 3 (E.subgroupOf N) := CFSG.Open.IsElemAbelian.subgroupOf hE N

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.ComponentClassification.AS76b
open Subgroup
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

public theorem exists_elemAbelian_four {H : Subgroup G} (h : 1 < Open.pRank 2 H) :
    ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian 2 E ∧ Nat.card E = 4 := by
  obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank one_lt_two H
  have hdiv : 2 ^ 2 ∣ Nat.card E := by
    rw [hcard]
    exact Nat.pow_dvd_pow 2 h
  obtain ⟨F, hFcard, -, hFE⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (H := (⊥ : Subgroup G)) (L := E) (by simp) hdiv bot_le
  exact ⟨F, hFE.trans hEH, IsElemAbelian.mono hE hFE, by simpa using hFcard⟩

end CFSG.ComponentClassification.AS76b

namespace CFSG.Asc75
open CFSG
open CFSG.Open
variable {G : Type*} [Group G]

public theorem exists_card_four [Finite G] {A : Subgroup G} (h : 2 ≤ CFSG.Open.pRank 2 A) :
    ∃ E : Subgroup G, E ≤ A ∧ IsElemAbelian 2 E ∧ Nat.card E = 4 := by
  obtain ⟨E₀, hE₀A, hE₀, hcard⟩ := CFSG.SectionRank.exists_pRank (p := 2) one_lt_two A
  have hdvd : 2 ^ 2 ∣ Nat.card E₀ := by rw [hcard]; exact pow_dvd_pow 2 h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥E₀) 2 hdvd
  refine ⟨K.map E₀.subtype, (Subgroup.map_subtype_le K).trans hE₀A, ?_, ?_⟩
  · exact IsElemAbelian.mono hE₀ (Subgroup.map_subtype_le K)
  · rw [Subgroup.card_map_of_injective E₀.subtype_injective, hK]
    norm_num

end CFSG.Asc75

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_two_of_le {E F : Subgroup G} (hFE : F ≤ E) (hE : IsElemAbelian 2 E) :
    IsElemAbelian 2 F := CFSG.Open.IsElemAbelian.mono hE hFE

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.HardMathSupport.Lang.E6Descent
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem isElemAbelian_mono {M : Type*} [Group M] {X E : Subgroup M} (hXE : X ≤ E)
    (hE : IsElemAbelian 3 E) : IsElemAbelian 3 X := CFSG.Open.IsElemAbelian.mono hE hXE

end CFSG.HardMathSupport.Lang.E6Descent

namespace CFSG.ComponentClassification.RankTwoSporadic
open Subgroup
open CFSG.Open
variable {W : Type*} {U : Type*} [Group W] [Group U] [Finite W]

omit [Finite W] in
public theorem isElemAbelian_map {E : Subgroup W} (hE : IsElemAbelian 2 E) (f : W →* U) :
    IsElemAbelian 2 (E.map f) := CFSG.Open.IsElemAbelian.map hE _

end CFSG.ComponentClassification.RankTwoSporadic

namespace CFSG.Quasithin.Vol2.Ch11.SecA
open CFSG.Open
open scoped Matrix
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.isElemAbelian_two_subgroupOf {V H : Subgroup G} (hV : IsElemAbelian 2 V) :
    IsElemAbelian 2 (V.subgroupOf H) := CFSG.Open.IsElemAbelian.subgroupOf hV H

end CFSG.Quasithin.Vol2.Ch11.SecA

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.Generation228.reduce_isElemAbelian_mono {p : ℕ} {G : Type*} [Group G] {E F : Subgroup G}
    (hE : IsElemAbelian p E) (hle : F ≤ E) : IsElemAbelian p F :=
  CFSG.Open.IsElemAbelian.mono hE hle

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.Quasithin.Fan86.Sigma3
open CFSG.Open
variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
public theorem elem_mono {E F : Subgroup H} (hFE : F ≤ E) (hE : IsElemAbelian 2 E) :
    IsElemAbelian 2 F := CFSG.Open.IsElemAbelian.mono hE hFE

end CFSG.Quasithin.Fan86.Sigma3

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Open

public theorem isElemAbelian_subgroupOf {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : IsElemAbelian p E) (D : Subgroup G) : IsElemAbelian p (E.subgroupOf D) :=
  CFSG.Open.IsElemAbelian.subgroupOf hE D

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b
