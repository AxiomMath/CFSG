module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront08
import CFSG.LocalAnalysis.UniquenessCase.UC22P22uc

namespace CFSG.LocalAnalysis.UniquenessCase.UC6.R869S
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem perfect_of_isProdOfCalC {M L : Subgroup G} (h : F08.IsProdOfCalC M L) : ⁅L, L⁆ = L := by
  obtain ⟨k, S, hS, hL⟩ := h
  have hpair : ∀ A ∈ List.ofFn S, ∀ B ∈ List.ofFn S, A ≤ normalizer (B : Set G) := by
    intro A hA B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
    by_cases hij : S j = S i
    · rw [hij]
      exact Subgroup.le_normalizer
    · exact uc22p22u_calC_normalizes (hS j) (hS i) hij
  have hLeq : L = ⨆ A ∈ List.ofFn S, A := by
    apply SetLike.coe_injective
    rw [hL, ← uc22p22u_prod_list_eq_iSup _ hpair, List.map_ofFn]
    rfl
  have hle : ∀ A ∈ List.ofFn S, A ≤ L := fun A hA => by
    rw [hLeq]
    exact le_iSup₂ (f := fun A (_ : A ∈ List.ofFn S) => A) A hA
  refine le_antisymm (CFSG.Quasithin.A3.commutator_self_le L) ?_
  calc L = ⨆ A ∈ List.ofFn S, A := hLeq
    _ ≤ ⁅L, L⁆ := iSup₂_le fun A hA => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
      calc S i = ⁅S i, S i⁆ := (hS i).2.1.symm
        _ ≤ ⁅L, L⁆ := Subgroup.commutator_mono (hle _ hA) (hle _ hA)

end CFSG.LocalAnalysis.UniquenessCase.UC6.R869S
