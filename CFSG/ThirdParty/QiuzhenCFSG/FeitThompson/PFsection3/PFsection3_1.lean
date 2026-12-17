module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection3.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_9

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 3: Theorem (3.1)
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section3
universe u
universe v

/-! ## (3.1) -/

/-- Peterfalvi Hypothesis (3.1). -/
@[expose] public def hypothesis_3_1_statement {G : Type u} [Group G] [Finite G]
    (W1 W2 W : Subgroup G) : Prop :=
  isCyclicTIHypothesis W1 W2 W

end CFSG.Section3

end

namespace CFSG.BenderSuzuki.PFAppendixIV
universe u

public theorem step7_classSumScalar_one
    {G : Type u} {V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module Complex V] [FiniteDimensional Complex V]
    (rho : Representation Complex G V) [Representation.IsIrreducible rho] :
    Theory.Character.classSumScalar (ρ := rho) (ConjClasses.mk (1 : G)) = 1 := by
  have hmem : (1 : G) ∈ (ConjClasses.mk (1 : G)).carrier :=
    (ConjClasses.mem_carrier_iff_mk_eq).2 rfl
  have hscalar := Theory.Character.classSumScalar_eq_card_mul_character_div
    (ρ := rho) (ConjClasses.mk (1 : G)) hmem
  have : Nontrivial V := Theory.Character.irreducible_nontrivial (ρ := rho)
  have hdimPos : 0 < Module.finrank Complex V :=
    (Module.finrank_pos_iff (R := Complex) (M := V)).2 inferInstance
  have hcharNe : rho.character 1 ≠ 0 := by
    have hdimNe : ((Module.finrank Complex V : Complex) ≠ 0) := by
      exact_mod_cast Nat.ne_of_gt hdimPos
    simpa [Representation.character] using hdimNe
  rw [hscalar, step7_card_conjClass_one]
  field_simp [hcharNe]
  norm_num

end CFSG.BenderSuzuki.PFAppendixIV
