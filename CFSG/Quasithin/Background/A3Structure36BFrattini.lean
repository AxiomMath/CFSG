
module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Mathlib.GroupTheory.Frattini
import CFSG.Shared.Quasithin.Background.A1bPGroups

public section

namespace CFSG.Quasithin.A36B

open CFSG.SectionRank.Ccomm

variable {X : Type} [Group X]

theorem mem_ker_frattiniAction_conjNormal (R : Subgroup X) [R.Normal] (P : Subgroup R)
    [P.Characteristic] (x : X) :
    x ∈ ((frattiniAction P).comp (MulAut.conjNormal : X →* MulAut R)).ker ↔
      ActsTriviallyOnFrattiniQuotient (P.map R.subtype) x := by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, mem_ker_frattiniAction_iff]
  unfold ActsTriviallyOnFrattiniQuotient
  rw [frattiniIn_map_subtype]
  constructor
  · intro h d hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    refine ⟨_, h d₀ hd₀, ?_⟩
    simp [MulAut.conjNormal_apply]
  · intro h d hd
    obtain ⟨y, hy, hyd⟩ := h (R.subtype d) ⟨d, hd, rfl⟩
    have hy' : y = d⁻¹ * MulAut.conjNormal x d := by
      apply Subtype.ext
      have := hyd
      simpa [MulAut.conjNormal_apply] using this
    rw [← hy']
    exact hy

end CFSG.Quasithin.A36B
