module

public import CFSG.RankThree.PartTwo.Sec14.Item14ListStatements
public import CFSG.RankThree.PartTwo.Sec15.Notation
import CFSG.RankThree.PartOne.S12.ModelTransport
import CFSG.RankThree.PartTwo.Sec14.Item14Tools
import CFSG.RankThree.PartTwo.Sec15.Item152Proof
import CFSG.RankThree.PartTwo.Sec15.SimsBaumannIndexTwo

public section

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck155

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec14 CFSG.GH74.GLS
open CFSG.Open (StatedClassicalModel)

@[expose] def EvenPerfectSection : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (e : ℕ), 1 ≤ e →
    (haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; Sec4.IsoLThreePi X 2 e) →
    ∀ (Q : Type) [Group Q] [Finite Q] (H : Subgroup X) (N : Subgroup H) [N.Normal],
      Nonempty (Q ≃* ↥H ⧸ N) → Group.IsPerfect Q → Nontrivial Q → CFSG.pCore 2 Q = ⊥ →
      IsSimpleGroup Q ∧
      ((∃ j : ℕ, 2 ≤ j ∧ StatedClassicalModel Q .PSL 2 2 j) ∨
        StatedClassicalModel Q .PSL 2 3 2 ∨
        (∃ f : ℕ, 1 ≤ f ∧ f ∣ e ∧
          (haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; IsLThreeEpsAt Q 2 f)))

@[expose] def SimpleOrderFacts : Prop :=
  ∀ (K : Type) [Group K] [Finite K], IsSimpleGroup K →
    ((∃ j : ℕ, 3 ≤ j ∧ StatedClassicalModel K .PSL 2 2 j) ∨ StatedClassicalModel K .PSL 2 3 2) →
    IsEmpty (K ≃* alternatingGroup (Fin 7)) ∧ IsEmpty (K ≃* alternatingGroup (Fin 10)) ∧
    (∀ (p f : ℕ) [Fact p.Prime], ¬ IsLThreeEpsAt K p f) ∧
    (∀ (p e : ℕ) [Fact p.Prime], ¬ Sec4.IsoLThreePi K p e) ∧
    IsEmpty (K ≃* CFSG.Blueprint.NativeSporadic.M22) ∧
    IsEmpty (K ≃* CFSG.Blueprint.NativeSporadic.M12)

theorem nonempty_mulEquiv_alt5_of_statedClassicalModel {K : Type} [Group K]
    (hK : StatedClassicalModel K .PSL 2 2 2) : Nonempty (K ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨e⟩ := CFSG.RankThree.PartOne.projSL_of_statedClassicalModel hK
  obtain ⟨κ⟩ := Sec15.SimsBaumann.nonempty_projSL_four_equiv_alt5
  exact ⟨e.trans κ⟩

end CFSG.RankThree.PartTwo.Sec15.Liebeck155
