module

public import CFSG.Quasithin.Background.A3ComponentsBasic

public section

namespace CFSG.Quasithin.H13.F431.Un.OL

open CFSG.Quasithin
open scoped commutatorElement

section PerfectCore

variable {G : Type*} [Group G]

theorem derivedSeriesOf_succ_le {M N : Subgroup G} (hc : ⁅N, N⁆ ≤ M) (n : ℕ) :
    derivedSeriesOf N (n + 1) ≤ derivedSeriesOf M n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [derivedSeriesOf_succ N (n + 1), derivedSeriesOf_succ M n]
    exact Subgroup.commutator_mono ih ih

end PerfectCore

section Sup

variable {G : Type*} [Group G]

end Sup

end CFSG.Quasithin.H13.F431.Un.OL
