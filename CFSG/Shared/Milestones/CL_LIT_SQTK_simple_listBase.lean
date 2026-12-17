module

public import CFSG.Milestones.CL_LIT_SQTK_simple_listBase

namespace CFSG.Quasithin.F6

public theorem sqtkSimpleList_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : CFSG.Milestones.SQTKSimpleList Y) : CFSG.Milestones.SQTKSimpleList X := by
  open CFSG.SectionRank in
  rcases h with ⟨n, h5, h8, ⟨e'⟩⟩ | ⟨p, hp, hp2, h⟩ | h | ⟨n, hn, h⟩ | ⟨s, hs, ⟨e'⟩⟩
  · exact Or.inl ⟨n, h5, h8, ⟨e.trans e'⟩⟩
  · refine Or.inr (Or.inl ⟨p, hp, hp2, ?_⟩)
    rcases h with ⟨f, hf, h⟩ | h | h
    · exact Or.inl ⟨f, hf, statedClassicalModel_of_mulEquiv e h⟩
    · exact Or.inr (Or.inl (statedClassicalModel_of_mulEquiv e h))
    · exact Or.inr (Or.inr (statedClassicalModel_of_mulEquiv e h))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases h with ⟨f, h⟩ | h
    · refine Or.inl ⟨f, ?_⟩
      rcases h with ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, hf', h⟩ |
          ⟨hf, hf', h⟩
      · exact Or.inl ⟨hf, statedClassicalModel_of_mulEquiv e h⟩
      · exact Or.inr (Or.inl ⟨hf, statedClassicalModel_of_mulEquiv e h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hf, statedClassicalModel_of_mulEquiv e h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, statedClassicalModel_of_mulEquiv e h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hf, chevalleyExceptionalModel_of_mulEquiv e h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hf, chevalleyExceptionalModel_of_mulEquiv e h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hf, hf', reeTitsModel_of_mulEquiv e h⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hf, hf', EvenSporadicStandard.Induction.RuSz.suzukiModel_of_equiv e h⟩))))))
    · exact Or.inr (reeTitsModel_of_mulEquiv e h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, statedClassicalModel_of_mulEquiv e h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, ⟨e.trans e'⟩⟩)))

end CFSG.Quasithin.F6
