module

public import CFSG.LocalAnalysis.StandardType.PhanELocalClsT
import CFSG.ClassicalInvolution.Phan.Geometry.Collinear
import CFSG.Mathlib.LinearAlgebra.Dimension.Finrank

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public theorem plh_plane_finrank_inf {a b t : Submodule K (Fin 4 → K)}
    (ha1 : finrank K a = 1) (hb1 : finrank K b = 1) (ht1 : finrank K t = 1)
    (hab : a ≠ b) (htV : t ≤ Vtail)
    (h3 : finrank K ↥(a.map tailProj ⊔ b.map tailProj ⊔ t) = 3) :
    finrank K ↥(a ⊔ b ⊔ t) = 3 ∧ (a ⊔ b ⊔ t) ⊓ Vsub 4 1 = ⊥ := by
  have hab2 : finrank K ↥(a ⊔ b) = 2 := finrank_sup_of_ne_pts ha1 hb1 hab
  have hsupdim := Submodule.finrank_sup_add_finrank_inf_eq (a ⊔ b) t
  rw [hab2, ht1] at hsupdim
  have hle : finrank K ↥(a ⊔ b ⊔ t) ≤ 3 := by omega
  have hmap : (a ⊔ b ⊔ t).map tailProj = a.map tailProj ⊔ b.map tailProj ⊔ t := by
    rw [map_tailProj_sup (a ⊔ b) t, map_tailProj_sup a b, map_tailProj_of_le htV]
  have hge : 3 ≤ finrank K ↥(a ⊔ b ⊔ t) := by
    have hml := Submodule.finrank_map_le tailProj (a ⊔ b ⊔ t)
    rw [hmap, h3] at hml
    exact hml
  have hH : finrank K ↥(a ⊔ b ⊔ t) = 3 := le_antisymm hle hge
  refine ⟨hH, ?_⟩
  apply plh_inf_Vsub_eq_bot_of_finrank_map_eq
  rw [hmap, h3, hH]

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public lemma plh_finrank_three {a b t : Submodule K (Fin 4 → K)} (ha : BPt a) (hb : BPt b)
    (ht : BPt t) (hab : a ≠ b) (htab : ¬ t ≤ a ⊔ b) :
    finrank K ↥(a ⊔ b ⊔ t) = 3 := by
  have hab2 : finrank K ↥(a ⊔ b) = 2 := finrank_sup_of_ne_pts ha.2 hb.2 hab
  have hdisj : Disjoint (a ⊔ b) t := by
    rw [disjoint_iff, inf_comm]
    exact (plh_inf_eq_bot_iff ht.2).mpr htab
  rw [finrank_sup_of_disjoint hdisj, hab2, ht.2]

end CFSG.ClassicalInvolution.Phan.PhanE
