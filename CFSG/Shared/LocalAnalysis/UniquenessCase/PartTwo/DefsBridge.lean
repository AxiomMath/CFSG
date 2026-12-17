module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Basic
public import CFSG.Quasithin.Background.E3Defs
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsBridge
import CFSG.Quasithin.Background.E3Weak

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s16b_comm_eq_bot_of_le_M (D : Data G) {V₀ V : Subgroup G} (h : Hyp125 D V₀ V)
    (hW : ⁅E3.wClos V 0 D.T, V⁆ = ⊥) {g : G} (hg : conjSubgroup V g ≤ D.M) :
    ⁅V, conjSubgroup V g⁆ = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hV2 : IsPGroup 2 V := h.isElemAbelian.isPGroup
  obtain ⟨m, hmM, hm⟩ := RankThree.PartTwo.Sec11.Item1120V0Bar.exists_conj_mem_of_isPGroup D.sylowM hg
    (E3.isPGroup_conjSubgroup hV2 g)
  have hle : conjSubgroup V (g * m) ≤ D.T := by
    rw [← conjSubgroup_conjSubgroup]
    intro x hx
    rw [mem_conjSubgroup_iff] at hx
    have := hm _ hx
    simpa [mul_assoc] using this
  have hle0 : conjSubgroup V (g * m) ≤ E3.wClos V 0 D.T :=
    E3.le_wClos ⟨hle, g * m, le_rfl, E3.mQuot_self _⟩
  have h1 : ⁅V, conjSubgroup V (g * m)⁆ = ⊥ := by
    rw [Subgroup.commutator_comm]
    exact le_bot_iff.1 ((Subgroup.commutator_mono hle0 le_rfl).trans hW.le)
  have hVm : conjSubgroup V m⁻¹ = V :=
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (h.pairFacts.le_normalizer (by simpa using hmM))
  have h2 := E3.conjSubgroup_commutator V (conjSubgroup V (g * m)) m⁻¹
  rw [h1, E3.conjSubgroup_bot, hVm, conjSubgroup_conjSubgroup, mul_inv_cancel_right] at h2
  exact h2.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
