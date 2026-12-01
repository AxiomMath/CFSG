module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Thompson
public import CFSG.Certificates.Kernel.Th.S.Hsw

public section

namespace CFSG.KC.Th.Hsw

open TauCeti

@[expose] def code {n : Nat} (l : Fin n × Bool) : Nat := 2 * l.1.val + (if l.2 then 0 else 1)

@[expose] def wordNat {n : Nat} : List (Fin n × Bool) → Nat
  | [] => 0
  | l :: w => code l + 256 * wordNat w

@[expose] def ent {n : Nat} (w : List (Fin n × Bool)) : Nat := 4 * w.length + 4096 * wordNat w

/-- Transporting the generator bounds of a letter does not change its code. -/
private theorem code_cast {n m : Nat} (h : n = m) (l : Fin n × Bool) :
    code (Prod.map (Fin.cast h) id l) = code l := by
  cases h
  rfl

/-- Transporting the generator bounds of a word does not change its `wordNat`. -/
private theorem wordNat_cast {n m : Nat} (h : n = m) (w : List (Fin n × Bool)) :
    wordNat (w.map (Prod.map (Fin.cast h) id)) = wordNat w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp only [List.map_cons, wordNat, code_cast h l, ih]

/-- Transporting the generator bounds of a word does not change its `ent`. -/
private theorem ent_cast {n m : Nat} (h : n = m) (w : List (Fin n × Bool)) :
    ent (w.map (Prod.map (Fin.cast h) id)) = ent w := by
  simp only [ent, List.length_map, wordNat_cast h w]

/-- Transporting a relator expression along an equality of generator counts transports its compiled
word letterwise. -/
private theorem toWord_cast {n m : Nat} (h : n = m) (r : Relator (Fin n)) :
    (cast (congrArg (fun k => Relator (Fin k)) h) r : Relator (Fin m)).toWord =
      r.toWord.map (Prod.map (Fin.cast h) id) := by
  cases h
  simp

/-- Mapping over a list transported along an equality of element types maps the transported
function. -/
private theorem map_cast_list {α β γ : Type} (h : α = β) (l : List α) (f : β → γ) :
    (cast (congrArg List h) l).map f = l.map fun a => f (cast h a) := by
  cases h
  rfl

theorem relatorList_eq : (Sporadic.Thompson.relatorList.map fun r => ent r.toWord) = list := by
  simp only [Sporadic.Thompson.relatorList, Sporadic.Thompson.relatorsOne,
    Sporadic.Thompson.relatorsTwo, Sporadic.Thompson.relatorsThree, Sporadic.Thompson.relatorsFour,
    Sporadic.Thompson.relatorsFive, Sporadic.Thompson.relatorsSix, Relator.commInvInv, Relator.conj,
    Relator.div, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    Relator.toWord_gen, Relator.toWord_inv, Relator.toWord_mul, Relator.toWord_pow,
    Relator.toWord_comm]
  decide

theorem relators_eq : (Sporadic.Thompson.presentation.relators.map ent) = list := by
  -- `Sporadic.Thompson.presentation` is a sealed row, so its generator count is `8` only
  -- propositionally, and its transcribed relators are the compiled words of `relatorList`
  -- transported along that equality. The transport leaves `ent` unchanged.
  have h8 : (8 : Nat) = Sporadic.Thompson.presentation.generatorCount :=
    Sporadic.Thompson.presentation_generatorCount.symm
  have hq : Relator (Fin 8) = Relator (Fin Sporadic.Thompson.presentation.generatorCount) :=
    congrArg (fun k => Relator (Fin k)) h8
  have key : ∀ e : List (Relator (Fin 8)) =
      List (Relator (Fin Sporadic.Thompson.presentation.generatorCount)),
      (cast e Sporadic.Thompson.relatorList).map (ent ∘ Relator.toWord) = list := by
    intro e
    rw [show e = congrArg List hq from Subsingleton.elim _ _, map_cast_list hq]
    rw [show (Sporadic.Thompson.relatorList.map fun a => (ent ∘ Relator.toWord) (cast hq a)) =
        Sporadic.Thompson.relatorList.map fun r => ent r.toWord from
      List.map_congr_left fun a _ => by
        simp only [Function.comp_apply]
        rw [toWord_cast h8 a, ent_cast h8 a.toWord]]
    exact relatorList_eq
  rw [GroupPresentation.relators_def, List.map_map, Sporadic.Thompson.presentation_transcribed]
  exact key _

end CFSG.KC.Th.Hsw

end
