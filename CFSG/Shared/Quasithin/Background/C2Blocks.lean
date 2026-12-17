module

public import CFSG.Quasithin.Background.C2Blocks
import CFSG.Quasithin.Background.A3Structure312Iso

namespace CFSG.Quasithin.Vol2.Ch11.SecA
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem IsRankTwoLie2Derived.of_mulEquiv (e : X ≃* Y) (h : IsRankTwoLie2Derived X) :
    IsRankTwoLie2Derived Y := by
  rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | h | ⟨k, h⟩ | h | ⟨k, h⟩ | ⟨k, h⟩ | h
  · exact Or.inl ⟨k, IsPSL.of_mulEquiv e h⟩
  · exact Or.inr (Or.inl ⟨k, IsPSU.of_mulEquiv e h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, IsPSU.of_mulEquiv e h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, IsPSp4.of_mulEquiv e h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isAlt_congr e h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, IsG2.of_mulEquiv e h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IsPSU.of_mulEquiv e h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, Is3D4.of_mulEquiv e h⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, Is2F4.of_mulEquiv e h⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (IsTits.of_mulEquiv e h)))))))))

end CFSG.Quasithin.Vol2.Ch11.SecA
