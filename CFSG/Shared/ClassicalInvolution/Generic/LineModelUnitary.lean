module

public import CFSG.ClassicalInvolution.Generic.LineModelUnitary
import CFSG.ClassicalInvolution.Phan.Parabolic.Generation

namespace CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups
variable {G : Type} [Group G] {K' : Type} [Field K'] [Finite K'] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K' p]

public theorem UnitaryA2Pair.unitaryBlockStandardPair_sup (hK : Nat.card K' = (p ^ f) ^ 2)
    (hq : p ^ f ≠ 2) {E P Q : Subgroup G} (h : UnitaryA2Pair K' p f E P Q) :
    Phan.UnitaryBlockStandardPair K' p f (P ⊔ Q) P Q := by
  obtain ⟨θ, hker, hP, hQ, -, -⟩ := h
  have e : ∀ B : Subgroup (Phan.Su K' p f 3),
      B.map (MulAut.conj (1 : Phan.Su K' p f 3)⁻¹).toMonoidHom = B := fun B => by
    rw [inv_one]
    exact conjSub_one B
  refine ⟨θ, 1, ?_, hker, Or.inl ⟨?_, ?_⟩⟩
  · rw [MonoidHom.range_eq_map, ← Phan.B12_sup_B23_eq_top hK hq, Subgroup.map_sup, hP, hQ]
  · rw [e, hP]
  · rw [e, hQ]

end CFSG.ClassicalInvolution.Generic
