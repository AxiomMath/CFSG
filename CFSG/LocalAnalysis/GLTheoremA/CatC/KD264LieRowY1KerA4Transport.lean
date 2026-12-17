module

public import CFSG.Open.Defs
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264LieA4

open CFSG.Open

@[expose] def KerConcl {G : Type} [Group G] (E : Subgroup G) : Prop :=
  ∃ F ≤ E, Nat.card F = 9 ∧ ∃ H : Subgroup G,
    H ≤ Subgroup.centralizer (F : Set G) ∧
    CFSG.Open.IsSubnormal H (Subgroup.centralizer (F : Set G)) ∧
    CFSG.Open.IsQuasisimple ↥H ∧ 3 ∣ Nat.card (↥H ⧸ Subgroup.center ↥H)

section Transport

variable {G G' : Type} [Group G] [Group G']

theorem kerConcl_of_equiv (φ : G ≃* G') (E : Subgroup G)
    (h : KerConcl (E.map φ.toMonoidHom)) : KerConcl E := by
  obtain ⟨F', hF'E, hF'card, H', hH'C, hH'sub, hH'q, hH'dvd⟩ := h
  refine ⟨F'.map φ.symm.toMonoidHom, ?_, ?_, H'.map φ.symm.toMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp (hF'E hy)
    have hyz : φ.symm y = z := by rw [← hzy]; simp
    rw [MulEquiv.coe_toMonoidHom, hyz]
    exact hz
  · rw [Subgroup.card_map_of_injective φ.symm.injective]
    exact hF'card
  · rw [← map_centralizer_subgroup φ.symm F']
    exact Subgroup.map_mono hH'C
  · rw [← map_centralizer_subgroup φ.symm F']
    exact isSubnormal_map φ.symm hH'sub
  · exact GLTheoremB.MovingAround.Lemma1314.openQuasi_of_equiv (MulEquiv.subgroupMap φ.symm H') hH'q
  · have hc := card_quot_center_congr (MulEquiv.subgroupMap φ.symm H').symm
    exact (congrArg (fun n => 3 ∣ n) hc).mpr hH'dvd

end Transport

end CFSG.LocalAnalysis.GLTheoremA.KD264LieA4

end
