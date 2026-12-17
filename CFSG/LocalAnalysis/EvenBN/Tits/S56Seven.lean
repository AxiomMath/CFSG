module

public import CFSG.LocalAnalysis.EvenBN.Tits.S56Five

public section

set_option linter.unusedSectionVars false

namespace CFSG.LocalAnalysis.EvenBN.Tits

open Subgroup CFSG.Sporadic.Schreier.Tits

namespace Data

variable {G : Type} [Group G] [Finite G] {d : Data G}

theorem s56_mem_Q2_iff {m : G} : m ∈ d.s56Q2 ↔ m ∈ d.M ∧ ∀ e ∈ d.E, e * m = m * e := by
  rw [s56Q2, mem_inf, mem_centralizer_iff]
  exact Iff.rfl

theorem Hyp.s56_mem_A_iff (hd : d.Hyp) {a : G} : a ∈ d.A ↔ a ∈ d.E ∨ d.t * a ∈ d.E :=
  mem_sup_zpowers_iff hd.t_mul_self fun _p hp => hd.L_comm_t (s56_E_le_L d hp)

end Data

end CFSG.LocalAnalysis.EvenBN.Tits

end

namespace CFSG.LocalAnalysis.EvenBN.Tits.N.P2b
open Subgroup
open CFSG.LocalAnalysis.EvenBN.Tits
open CFSG.LocalAnalysis.EvenBN.Tits.Data
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {d : Data G}

public theorem t_mem_Q2 (hd : d.Hyp) : d.t ∈ d.s56Q2 :=
  s56_mem_Q2_iff.2 ⟨s56_A_le_M d (Subgroup.mem_sup_right (mem_zpowers _)),
    fun _e he => hd.L_comm_t (s56_E_le_L d he)⟩

end CFSG.LocalAnalysis.EvenBN.Tits.N.P2b
