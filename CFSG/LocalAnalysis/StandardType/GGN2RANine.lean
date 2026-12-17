module

public import CFSG.LocalAnalysis.StandardType.GGN2Defs
public import CFSG.LocalAnalysis.StandardType.GGTPNThmRAC5

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem ggN2RA_not_nine
    {X : Type} [Group X] [Finite X] {A Ab : Subgroup (MulAut X)}
    {σ : MulAut X} {J : Subgroup X}
    (hd : GGTPNDatumB 3 (3 ^ 5) (fun _ _ => True) A Ab σ J)
    (hhX : GGHasLabel (⟨.twA, 8, 1⟩ : LargeEvenLabel) (X ⧸ Subgroup.center X)) : False := by
  obtain ⟨⟨hloc, ⟨hAb, -, -⟩, -, hrank, hnum, -, -, hm⟩, -⟩ := hd
  have hperf : commutator X = ⊤ := hm.1
  have hcardA : Nat.card A ≤ 3 ^ (3 + 1) := by
    have h := hnum.1
    norm_num at h ⊢
    omega
  have hb : 3 ≤ 2 := ggKacRA_nonsplit_rank_bound (N := 9) (b := 3) (labX := ⟨.twA, 8, 1⟩)
    hperf hAb hrank (by simp [LargeEvenInLambda2]) rfl rfl (by norm_num) (by norm_num) hcardA hhX
  omega

theorem ggN2RA_row_six {X : Type} [Group X] {J : Subgroup X}
    (hhJ : GGHasLabel (⟨.twA, 3, 1⟩ : LargeEvenLabel) (↥J ⧸ Subgroup.center ↥J))
    (hhX : GGHasLabel (⟨.twA, 5, 1⟩ : LargeEvenLabel) (X ⧸ Subgroup.center X)) :
    GGTPNRow 3 J := by
  refine ⟨⟨.twA, 3, 1⟩, ⟨.twA, 5, 1⟩, ?_, ?_, ?_, hhJ, hhX⟩
  · simp [LargeEvenInLambda2]
  · simp [LargeEvenInLambda2]
  · simp [GGTablePRow]

end CFSG.StandardType

end
