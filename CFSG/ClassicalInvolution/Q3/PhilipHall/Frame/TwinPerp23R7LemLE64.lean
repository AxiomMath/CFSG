module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7LemLMain
public import CFSG.ClassicalInvolution.Q3.TL4D1ML32D
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.LemL

open CFSG.ClassicalInvolution.Q3

theorem not_hasS3Quot_of_perfect {E : Type} [Group E] (h : commutator E = ⊤) : ¬ HasS3Quot E := by
  rintro ⟨π, hπ⟩
  have hk := Group.Abelianization.commutator_le_ker (Equiv.Perm.sign.comp π)
  rw [h] at hk
  obtain ⟨x, hx⟩ := hπ (Equiv.swap (0 : Fin 3) 1)
  have h2 := hk (Subgroup.mem_top x)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hx, Equiv.Perm.sign_swap (by decide)] at h2
  exact absurd h2 (by decide)

theorem e64NoS3_proved : E64NoS3 :=
  not_hasS3Quot_of_perfect (commutator_top_of_perfect TL4.e64_perfect)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.LemL
