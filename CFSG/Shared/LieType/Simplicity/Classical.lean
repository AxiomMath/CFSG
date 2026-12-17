module

public import CFSG.Blueprint.Catalog
import CFSG.LieType.Simplicity.Classical

namespace CFSG.ComponentClassification.CatLeafProof.X10Sp
open CFSG
open CFSG.Blueprint
open CFSG.Open

public theorem isSimpleGroup_of_lieModel_psl {X : Type} [Group X] {n p f : ℕ} (hn : n ≠ 0)
    (h : LieModel X .PSL n p f) : IsSimpleGroup X :=
  (LieType.Simplicity.fam_PSL_simplicity X n p f (LieModel.statedClassicalModel_of_ne_zero hn h)).2

end CFSG.ComponentClassification.CatLeafProof.X10Sp

namespace CFSG.ClassicalInvolution.Q3.TL4.S289
open CFSG
open CFSG.Open
open CFSG.Blueprint
open scoped commutatorElement
variable {Q : Type} [Group Q]

public theorem isSimpleGroup_of_lieModel3 {p f : ℕ}
    (h : LieModel Q .PSL 3 p f ∨ LieModel Q .PSU 3 p f) : IsSimpleGroup Q := by
  rcases h with h | h
  · rcases h with ⟨-, h⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
    · exact (LieType.Simplicity.fam_PSL_simplicity Q 3 p f h).2
    · simp [chevalleyExceptionalTags] at ht
    · simp [reeTitsTags] at ht
    · cases ht
  · rcases h with ⟨-, h⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
    · exact (ClassicalGroups.Unitary.fam_PSU_simplicity Q 3 p f h).2
    · simp [chevalleyExceptionalTags] at ht
    · simp [reeTitsTags] at ht
    · cases ht

end CFSG.ClassicalInvolution.Q3.TL4.S289

namespace CFSG.OddStandard.ONanRec

public theorem isSimpleGroup_of_lieModel_PSL {X : Type} [Group X] {n p f : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSL n p f) : IsSimpleGroup X :=
  (CFSG.LieType.Simplicity.fam_PSL_simplicity _ _ _ _ (h.statedClassicalModel (by decide))).2

end CFSG.OddStandard.ONanRec

namespace CFSG.OddStandard.Seitz77.CaseB45
open CFSG.Open
open CFSG.Blueprint

public theorem isSimpleGroup_of_lieModel_psl_three_four {K : Type} [Group K]
    (h : LieModel K .PSL 3 2 2) : IsSimpleGroup K :=
  (CFSG.LieType.Simplicity.fam_PSL_simplicity _ _ _ _ (h.statedClassicalModel (by decide))).2

end CFSG.OddStandard.Seitz77.CaseB45

namespace CFSG.OddStandard.SmallF3.Omega
open CFSG.Blueprint
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem l515S_simple_of_u33 (h : LieModel X .PSU 3 3 1) : IsSimpleGroup X :=
  (CFSG.LieType.Simplicity.fam_classical_converse X
    ⟨.PSU, 3, 3, 1, h.statedClassicalModel_of_ne_zero (by norm_num)⟩).2.2

end CFSG.OddStandard.SmallF3.Omega
