module

public import CFSG.Quasithin.Background.B5Statement
import CFSG.Quasithin.Background.A3Structure312Iso

namespace CFSG.Quasithin.FFC
open CFSG.Open
variable {V : Type} [CommGroup V]

omit [CommGroup V] in
public theorem B56QuasisimpleList.of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : B56QuasisimpleList Y) : B56QuasisimpleList X := by
  rcases h with ⟨n, K, hK, hf, hc, ⟨e'⟩⟩ | ⟨n, K, hK, hf, hc, ⟨e'⟩⟩ | ⟨n, K, hK, hf, hc, ⟨e'⟩⟩ |
    ⟨n, K, hK, hf, hc, ⟨e'⟩⟩ | h5 | h6 | h7 | ⟨K, hK, hf, hc, ⟨e'⟩⟩ | h9 | h10
  · exact Or.inl ⟨n, K, hK, hf, hc, ⟨e.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨n, K, hK, hf, hc, ⟨e.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, K, hK, hf, hc, ⟨e.trans e'⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, K, hK, hf, hc, ⟨e.trans e'⟩⟩)))
  · obtain ⟨e'⟩ := h5
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans e'⟩))))
  · obtain ⟨e'⟩ := h6
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans e'⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (IsHat.of_mulEquiv e.symm h7)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨K, hK, hf, hc, ⟨e.trans e'⟩⟩)))))))
  · obtain ⟨e'⟩ := h9
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e.trans e'⟩))))))))
  · obtain ⟨e'⟩ := h10
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e.trans e'⟩))))))))

end CFSG.Quasithin.FFC
