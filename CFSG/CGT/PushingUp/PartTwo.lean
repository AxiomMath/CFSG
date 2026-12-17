module

public import CFSG.CGT.PushingUp.CampbellPair
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Shared.RankThree.PartOne.S12.PushingUp

public section

namespace CFSG.CGT.PushingUp

open CFSG CFSG.RankThree.PartOne
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_centralizer_of_le_omegaOneCenterIn {T T₂ : Subgroup G}
    (hT₂ : T₂ ≤ omegaOneCenterIn T) : T ≤ Subgroup.centralizer (T₂ : Set G) := by
  intro t ht
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  obtain ⟨-, hc, -⟩ := mem_omegaOneCenterIn_iff.mp (hT₂ hx)
  exact (hc t ht).symm

omit [Finite G] in
theorem not_map_conj_le {M H : Subgroup G} (hHM : ¬ H ≤ M) {m : G} (hm : m ∈ M) :
    ¬ H.map (MulAut.conj m).toMonoidHom ≤ M := by
  intro h
  apply hHM
  intro x hx
  have h1 : m * x * m⁻¹ ∈ M := h ⟨x, hx, by simp [MulAut.conj_apply]⟩
  have : x = m⁻¹ * (m * x * m⁻¹) * m := by group
  rw [this]
  exact M.mul_mem (M.mul_mem (M.inv_mem hm) h1) hm

end CFSG.CGT.PushingUp
