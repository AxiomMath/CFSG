module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

namespace CFSG.EvenSmallLie.OmegaEight.Cover
open Subgroup
variable {U : Type*} [Group U]

public theorem length_le_card {M : Subgroup U} [Finite M] {l : List U} (hl : l.Nodup)
    (hM : ∀ g ∈ l, g ∈ M) : l.length ≤ Nat.card M := by
  classical
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  have hl' : (l.pmap (fun g hg => (⟨g, hg⟩ : M)) hM).Nodup :=
    hl.pmap fun _ _ _ _ h => congrArg Subtype.val h
  calc l.length = (l.pmap (fun g hg => (⟨g, hg⟩ : M)) hM).length := (List.length_pmap ..).symm
    _ = (l.pmap (fun g hg => (⟨g, hg⟩ : M)) hM).toFinset.card :=
      (List.toFinset_card_of_nodup hl').symm
    _ ≤ Fintype.card M := Finset.card_le_univ _

end CFSG.EvenSmallLie.OmegaEight.Cover
