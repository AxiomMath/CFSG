module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtY15111Cop

public section

namespace CFSG.Quasithin

namespace Y15111

variable {J : Type} [Group J]

theorem card_inf_le_of_mulEquiv {S : Type*} [Group S] [Finite S] {B V : Subgroup J}
    (e : ↥B ≃* S) (hV : ∀ v ∈ V, v * v = 1) {k : ℕ}
    (hS : Nat.card {s : S // s * s = 1} ≤ k) : Nat.card ↥(V ⊓ B) ≤ k := by
  refine le_trans ?_ hS
  have key : ∀ v : ↥(V ⊓ B), e ⟨v, (Subgroup.mem_inf.mp v.2).2⟩ *
      e ⟨v, (Subgroup.mem_inf.mp v.2).2⟩ = 1 := by
    intro v
    rw [← map_mul]
    have h1 : (⟨v, (Subgroup.mem_inf.mp v.2).2⟩ : ↥B) * ⟨v, (Subgroup.mem_inf.mp v.2).2⟩ = 1 :=
      Subtype.ext (hV v (Subgroup.mem_inf.mp v.2).1)
    rw [h1, map_one]
  refine Nat.card_le_card_of_injective
    (fun v => (⟨e ⟨v, (Subgroup.mem_inf.mp v.2).2⟩, key v⟩ : {s : S // s * s = 1})) ?_
  intro v w h
  have := e.injective (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.mk.inj this)

def conjEndSet (S : Set J) (c : J) (hS : ∀ s ∈ S, c * s * c⁻¹ ∈ S) : Function.End ↥S :=
  fun s => ⟨c * s * c⁻¹, hS s s.2⟩

end Y15111

end CFSG.Quasithin
