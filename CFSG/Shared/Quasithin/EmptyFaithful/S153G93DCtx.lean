module

public import CFSG.Quasithin.EmptyFaithful.S153G93DCtx
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.Quasithin.S153G93D.SL2N
variable {W : Type} [CommGroup W] [Finite W] {G₀ : Subgroup (MulAut W)} {K : Subgroup (MulAut W)} {S : Subgroup (MulAut W)} {a : MulAut W} {z : W}

public theorem le_normalizer_of_ctx1 (h : Ctx1 W G₀ K a S z) :
    G₀ ≤ Subgroup.normalizer (K : Set (MulAut W)) := by
  rw [h.G₀eq]
  refine sup_le (fun k hk => ?_) ?_
  · rw [Subgroup.mem_normalizer_iff]
    intro l
    exact ⟨fun hl => K.mul_mem (K.mul_mem hk hl) (K.inv_mem hk), fun hl => by
      have := K.mul_mem (K.mul_mem (K.inv_mem hk) hl) hk
      simpa [mul_assoc] using this⟩
  · rw [Subgroup.zpowers_le]
    exact mem_normalizer_of_aN h.aN h.a2

end CFSG.Quasithin.S153G93D.SL2N
