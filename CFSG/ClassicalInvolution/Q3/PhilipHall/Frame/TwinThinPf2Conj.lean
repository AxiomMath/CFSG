module

public import CFSG.ClassicalInvolution.Q3.AE.PermElt

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf

open CFSG.ClassicalInvolution.Q3.AE CFSG.ClassicalInvolution.Q3.AE.Wr

variable {n : ℕ}

theorem embed_trans_perm (ι : Fin 4 ↪ Fin n) (c : Equiv.Perm (Fin 4)) (a : Wr 4) :
    embed (c.toEmbedding.trans ι) a = embed ι (ofPerm c * a * (ofPerm c)⁻¹) := by
  classical
  have hrange : Set.range (c.toEmbedding.trans ι) = Set.range ι := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨c i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨c.symm j, by show ι (c (c.symm j)) = ι j; simp⟩
  refine Wr.ext (funext fun x => ?_) (Equiv.ext fun x => ?_)
  · rw [embed_vec, embed_vec]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hx
      have : ι j = (c.toEmbedding.trans ι) (c.symm j) := by
        show ι j = ι (c (c.symm j)); simp
      rw [this, embedVec_apply, ← this, embedVec_apply, ofPerm_conj_vec]
    · rw [embedVec_of_not_mem _ _ (by rwa [hrange]), embedVec_of_not_mem _ _ hx]
  · rw [embed_perm, embed_perm]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hx
      have : ι j = (c.toEmbedding.trans ι) (c.symm j) := by
        show ι j = ι (c (c.symm j)); simp
      rw [this, embedPerm_apply, ← this, embedPerm_apply, ofPerm_conj_perm]
      show ι (c (a.perm (c.symm j))) = ι ((c * a.perm * c⁻¹) j)
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    · rw [embedPerm_of_not_mem _ _ (by rwa [hrange]), embedPerm_of_not_mem _ _ hx]

theorem conj_kQ_cases : ∀ c : Equiv.Perm (Fin 4),
    (∀ k ∈ kList, ofPerm c * k * (ofPerm c)⁻¹ ∈ kList) ∨
      (∀ k ∈ kList, ofPerm c * k * (ofPerm c)⁻¹ ∈ kStarList) := by decide +kernel

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf
