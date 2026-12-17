module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Quasithin.Background.A3Structure38Facts

namespace CFSG.QuasithinUnique.Vol2Native
open CFSG.Quasithin
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem outSolvable_of_isSolvable_outer {X : Type} [Group X] (h : Group.IsSolvable (Outer X)) :
    OutSolvable X := by
  obtain ⟨n, hn⟩ := h.solvable
  refine ⟨n, fun x hx => ?_⟩
  have hmap := Subgroup.map_derivedSeries_eq (f := QuotientGroup.mk' (inner X))
    (QuotientGroup.mk'_surjective _) n
  have hx' : QuotientGroup.mk' (inner X) x ∈
      (Subgroup.derivedSeries (MulAut X) n).map (QuotientGroup.mk' (inner X)) := ⟨x, hx, rfl⟩
  rw [hmap, hn] at hx'
  have hxi : x ∈ inner X := (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hx')
  exact hxi

end CFSG.QuasithinUnique.Vol2Native
