module

public import CFSG.LocalAnalysis.StandardType.GGResLeaf
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

namespace CFSG.StandardType

public theorem l05nC2d_det_of_weyl {ι : Type} [Fintype ι] [DecidableEq ι] {M : CoxeterMatrix ι}
    {C : Matrix ι ι ℤ} (hM : GGIsWeylMatrix M) (hC : GGIntCartan M C) :
    GGIsTypeA M ∨ (GGIsTypeE6 M ∧ C.det = 3) ∨ C.det = 1 ∨ C.det = 2 ∨ C.det = 4 := by
  rcases hM with ⟨n, e, hn, h | ⟨hn2, h⟩ | ⟨hn4, h⟩⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ |
    ⟨e, h⟩
  · exact Or.inl ⟨n, e, hn, h⟩
  · subst h
    have hd : C.det = 2 := by
      rw [l05nL3_det_eq_of_reindex (ggIntCartan_B n) (ggAtMostOneMultipleEdge_B n) e hC,
        CartanMatrix.B_det (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · subst h
    have hd : C.det = 4 := by
      rw [l05nL3_det_eq_of_reindex (ggIntCartan_D n) (ggAtMostOneMultipleEdge_D n) e hC,
        show (CartanMatrix.D n).submatrix Fin.rev Fin.rev =
          (CartanMatrix.D n).submatrix Fin.revPerm Fin.revPerm from rfl,
        Matrix.det_submatrix_equiv_self, CartanMatrix.D_det (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  · subst h
    have hd : C.det = 3 := by
      rw [l05nL3_det_eq_of_reindex ggIntCartan_E₆ ggAtMostOneMultipleEdge_E₆ e hC,
        CartanMatrix.E₆_det]
    exact Or.inr (Or.inl ⟨⟨e, rfl⟩, hd⟩)
  · subst h
    have hd : C.det = 2 := by
      rw [l05nL3_det_eq_of_reindex ggIntCartan_E₇ ggAtMostOneMultipleEdge_E₇ e hC,
        CartanMatrix.E₇_det]
    exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · subst h
    have hd : C.det = 1 := by
      rw [l05nL3_det_eq_of_reindex ggIntCartan_E₈ ggAtMostOneMultipleEdge_E₈ e hC,
        CartanMatrix.E₈_det]
    exact Or.inr (Or.inr (Or.inl hd))
  · subst h
    have hd : C.det = 1 := by
      rw [l05nL3_det_eq_of_reindex ggIntCartan_F₄ ggAtMostOneMultipleEdge_F₄ e hC,
        CartanMatrix.F₄_det]
    exact Or.inr (Or.inr (Or.inl hd))
  · subst h
    have hd : C.det = 1 := by
      rw [l05nL3_det_eq_of_reindex ggIntCartan_G₂ ggAtMostOneMultipleEdge_G₂ e hC,
        CartanMatrix.G₂_det]
    exact Or.inr (Or.inr (Or.inl hd))

end CFSG.StandardType
