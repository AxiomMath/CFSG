module

public import CFSG.CharacterTheory.Blocks.InnerProduct
import CFSG.CharacterTheory.Blocks.NormOne
import CFSG.CharacterTheory.Blocks.NormTwo

namespace CFSG.PSL2Table

public theorem mem_blocksIrr_of_norm_one {G : Type} [Group G] [Fintype G] {f : G → ℂ}
    (hf : f ∈ BlocksVChar G) (hn : BlocksInnerProduct f f = 1) (hpos : 0 < (f 1).re) :
    f ∈ BlocksIrr G := by
  obtain ⟨χ, hpos' | hneg⟩ := blocksVChar_norm_one_signed_irreducible hf hn
  · rw [hpos']
    exact χ.2
  · exfalso
    have h1 := blocksIrr_identity_re_pos χ
    rw [hneg, Pi.neg_apply, Complex.neg_re] at hpos
    linarith

end CFSG.PSL2Table
