module

public import CFSG.LieType.SeitzGeneration.HeisTorusU87Arith
import CFSG.Mathlib.Logic.Equiv.Fin.Rotate

namespace CFSG.StandardType

public theorem oaG_image_rot {k n : ℕ} {π₁' π₂' : Fin (k + 4) ≃ Fin n}
    (hπ₂' : π₂' = (finRotate (k + 4)).trans π₁') {P : Finset (Fin (k + 3))}
    (hP : P ⊆ Finset.univ.erase (0 : Fin (k + 3))) :
    (fun i => π₁' i.castSucc) '' (P : Set (Fin (k + 3))) =
      (fun j => π₂' j.castSucc) ''
        ((P.image (finRotate (k + 3)).symm : Finset (Fin (k + 3))) : Set (Fin (k + 3))) := by
  have hsymm_ne : ∀ i : Fin (k + 3), i ≠ 0 →
      (finRotate (k + 3)).symm i ≠ Fin.last (k + 2) := by
    intro i hi hlast
    apply hi
    calc i = (finRotate (k + 3)) ((finRotate (k + 3)).symm i) :=
          (Equiv.apply_symm_apply _ i).symm
      _ = (finRotate (k + 3)) (Fin.last (k + 2)) := by rw [hlast]
      _ = 0 := finRotate_last
  have hi0_of_mem : ∀ {i : Fin (k + 3)}, i ∈ P → i ≠ 0 := by
    intro i hi
    have h := hP (by simpa using hi)
    simpa using h
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(finRotate (k + 3)).symm i, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨i, by simpa using hi, rfl⟩
    · change π₂' (Fin.castSucc ((finRotate (k + 3)).symm i)) = π₁' (Fin.castSucc i)
      rw [oaG_pi2_castSucc_of_ne_last hπ₂' (hsymm_ne i (hi0_of_mem hi)),
        Equiv.apply_symm_apply]
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    refine ⟨i, by simpa using hi, ?_⟩
    change π₁' (Fin.castSucc i) = π₂' (Fin.castSucc ((finRotate (k + 3)).symm i))
    rw [oaG_pi2_castSucc_of_ne_last hπ₂' (hsymm_ne i (hi0_of_mem hi)),
      Equiv.apply_symm_apply]

end CFSG.StandardType
