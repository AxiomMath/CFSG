module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
public import Mathlib.Order.CompletePartialOrder

namespace CFSG.GorensteinWalter
universe u

/-- The join of subgroups normal in `B` is normal in `B`. -/
public lemma isNormalIn_iSup
    {G : Type u} [Group G] {ι : Type*} (X : ι → Subgroup G) (B : Subgroup G)
    (h : ∀ i : ι, IsNormalIn (X i) B) :
    IsNormalIn (⨆ i : ι, X i) B := by
  refine ⟨?_, ?_⟩
  · exact iSup_le (fun i => (h i).1)
  · intro b hb x hx
    rw [Subgroup.iSup_eq_closure] at hx
    refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases (Set.mem_iUnion).1 hy with ⟨i, hyi⟩
      exact (le_iSup (f := fun i : ι => X i) i) ((h i).2 b hb y hyi)
    · intro y hy
      rcases (Set.mem_iUnion).1 hy with ⟨i, hyi⟩
      exact (le_iSup (f := fun i : ι => X i) i) ((h i).2 b hb y⁻¹ ((X i).inv_mem hyi))
    · simp
    · intro y z _ _ hyP hzP
      simpa [mul_assoc, mul_left_comm, mul_right_comm] using (⨆ i : ι, X i).mul_mem hyP hzP

end CFSG.GorensteinWalter
