module

public import CFSG.LocalAnalysis.StandardType.GGResE6DepLabelDefs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType

open CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem ggResE6Dep_label_eq {a b : LargeEvenLabel} (ha2 : LargeEvenInLambda2 a)
    (hb2 : LargeEvenInLambda2 b) (ha : GGE6DepLabel a) (hb : GGE6DepLabel b) (hn : a.n = b.n) :
    a = b := by
  have hra : a.rank = 0 := by
    apply ltrcov_rank_zero ha2
    rcases ha with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hrb : b.rank = 0 := by
    apply ltrcov_rank_zero hb2
    rcases hb with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have htag : a.tag = b.tag := by
    rcases ha with ⟨haE, hda⟩ | ⟨hatw, hda⟩ <;>
      rcases hb with ⟨hbE, hdb⟩ | ⟨hbtw, hdb⟩
    · exact haE.trans hbE.symm
    · exfalso
      rw [hn] at hda
      exact l04fHL3_not_dvd_both b.n ⟨hda, hdb⟩
    · exfalso
      rw [hn] at hda
      exact l04fHL3_not_dvd_both b.n ⟨hdb, hda⟩
    · exact hatw.trans hbtw.symm
  have hrank : a.rank = b.rank := by rw [hra, hrb]
  cases a with
  | mk ta ra na =>
    cases b with
    | mk tb rb nb =>
      rw [LargeEvenLabel.mk.injEq]
      exact ⟨htag, hrank, hn⟩

end CFSG.StandardType
