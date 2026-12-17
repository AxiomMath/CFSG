module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.DoubleA3.Remark31Phi
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.GroupTheory.Frattini
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Constrained.DoubleA3.Defs

public section

namespace CFSG.QuasithinUnique.AppCS2

open CFSG.Open CFSG.QuasithinUnique Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

theorem conjSubgroup_frattiniOf (R : Subgroup G) (g : G) :
    CFSG.Quasithin.conjSubgroup (CFSG.QuasithinUnique.DoubleA3.frattiniOf R) g =
      CFSG.QuasithinUnique.DoubleA3.frattiniOf (CFSG.Quasithin.conjSubgroup R g) := by
  let e : ↥R ≃* ↥(CFSG.Quasithin.conjSubgroup R g) := (MulAut.conj g⁻¹).subgroupMap R
  have h1 := map_frattini_mulEquiv e
  unfold CFSG.QuasithinUnique.DoubleA3.frattiniOf
  rw [← h1, Subgroup.map_map, C5.conjSubgroup_def, Subgroup.map_map]
  rfl

theorem sq_mul_of_commute {a d : G} (ha2 : a ^ 2 = 1) (had : a * d = d * a) :
    (a * d) ^ 2 = d ^ 2 := by
  have h : Commute a d := had
  rw [h.mul_pow, ha2, one_mul]

variable [Finite G]

theorem sq_mem_frattiniOf {P : Subgroup G} (hP2 : IsPGroup 2 ↥P) {d : G} (hd : d ∈ P) :
    d ^ 2 ∈ CFSG.QuasithinUnique.DoubleA3.frattiniOf P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (IsPGroup 2 ↥P) := ⟨hP2⟩
  exact ⟨(⟨d, hd⟩ : P) ^ 2,
    CFSG.pth_power_mem_frattini_of_isPGroup (R := ↥P) (p := 2) (⟨d, hd⟩ : P),
    map_pow P.subtype (⟨d, hd⟩ : P) 2⟩

theorem frattiniOf_le_of_mul {D W D' : Subgroup G} (hD2 : IsPGroup 2 ↥D)
    (hWab : ∀ w ∈ W, ∀ w' ∈ W, w * w' = w' * w) (hW2 : ∀ w ∈ W, w ^ 2 = 1)
    (hWD : ∀ w ∈ W, ∀ d ∈ D, w * d = d * w)
    (hD' : ∀ e ∈ D', ∃ w ∈ W, ∃ d ∈ D, e = w * d) :
    CFSG.QuasithinUnique.DoubleA3.frattiniOf D' ≤ CFSG.QuasithinUnique.DoubleA3.frattiniOf D := by
  apply A5.S2.frat_le_of_forall
  · intro e he e' he'
    obtain ⟨w, hw, d, hd, rfl⟩ := hD' e he
    obtain ⟨w', hw', d', hd', rfl⟩ := hD' e' he'
    rw [commutator_mul_eq (hWab w hw w' hw') (hWD w hw d hd) (hWD w hw d' hd')
      (hWD w' hw' d hd) (hWD w' hw' d' hd')]
    exact CFSG.QuasithinUnique.DoubleA3.commutator_le_frattiniOf hD2
      (Subgroup.commutator_mem_commutator hd hd')
  · intro e he
    obtain ⟨w, hw, d, hd, rfl⟩ := hD' e he
    rw [sq_mul_of_commute (hW2 w hw) (hWD w hw d hd)]
    exact sq_mem_frattiniOf hD2 hd

theorem frattiniOf_eq_of_mul {D W D' : Subgroup G} (hD'2 : IsPGroup 2 ↥D') (hDD' : D ≤ D')
    (hWab : ∀ w ∈ W, ∀ w' ∈ W, w * w' = w' * w) (hW2 : ∀ w ∈ W, w ^ 2 = 1)
    (hWD : ∀ w ∈ W, ∀ d ∈ D, w * d = d * w)
    (hD' : ∀ e ∈ D', ∃ w ∈ W, ∃ d ∈ D, e = w * d) :
    CFSG.QuasithinUnique.DoubleA3.frattiniOf D' = CFSG.QuasithinUnique.DoubleA3.frattiniOf D := by
  refine le_antisymm (frattiniOf_le_of_mul (hD'2.to_le hDD') hWab hW2 hWD hD') ?_
  apply A5.S2.frat_le_of_forall
  · intro a ha b hb
    exact CFSG.QuasithinUnique.DoubleA3.commutator_le_frattiniOf hD'2
      (Subgroup.commutator_mem_commutator (hDD' ha) (hDD' hb))
  · intro a ha
    exact sq_mem_frattiniOf hD'2 (hDD' ha)

end CFSG.QuasithinUnique.AppCS2
