module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15K21dStmt
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

namespace K21dA8Proof

@[expose] def K21dHyp {S : Type} [Group S] [Finite S] (U D E : Subgroup S) : Prop :=
  CFSG.ABGLocalTools.IsSylowOf 2 U ⊤ ∧ U ≤ D ∧ Group.IsSolvable ↥D ∧ E ≤ D ∧
    CFSG.Open.IsElemAbelian 3 E ∧ Nat.card E = 9 ∧
    ∃ u ∈ U ⊓ Subgroup.normalizer (E : Set S), ∀ e ∈ E, u * e * u⁻¹ = e⁻¹

@[expose] def K21dConcl {S : Type} [Group S] [Finite S] (U E : Subgroup S) : Prop :=
  ∃ x ∈ E, ∃ y ∈ E, x ≠ 1 ∧ y ≠ 1 ∧
    Nat.card ↥(U ⊓ Subgroup.normalizer (E : Set S) ⊓ Subgroup.centralizer ({x} : Set S)) ≠
      Nat.card ↥(U ⊓ Subgroup.normalizer (E : Set S) ⊓ Subgroup.centralizer ({y} : Set S))

theorem k21dGeomAt_iff (S : Type) [Group S] [Finite S] :
    K21dGeomAt S ↔ ∀ U D E : Subgroup S, K21dHyp U D E → K21dConcl U E := by
  constructor
  · intro h U D E ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact h U D E h1 h2 h3 h4 h5 h6 h7
  · intro h U D E h1 h2 h3 h4 h5 h6 h7
    exact h U D E ⟨h1, h2, h3, h4, h5, h6, h7⟩

section Transport

variable {S S' : Type} [Group S] [Group S']

theorem card_triple_map (φ : S ≃* S') (U E : Subgroup S) (x : S) :
    Nat.card ↥(U.map φ.toMonoidHom ⊓ Subgroup.normalizer ((E.map φ.toMonoidHom : Subgroup S') :
        Set S') ⊓ Subgroup.centralizer ({φ.toMonoidHom x} : Set S')) =
      Nat.card ↥(U ⊓ Subgroup.normalizer (E : Set S) ⊓ Subgroup.centralizer ({x} : Set S)) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv ?_)).symm
  intro g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, mem_map_iff_symm, mem_normalizer_map_mulEquiv, MulEquiv.coe_toMonoidHom]
  exact ⟨fun h => ⟨h.1, h.2.map φ⟩, fun h => ⟨h.1, h.2.of_map φ.injective⟩⟩

theorem K21dConcl.of_map [Finite S] [Finite S'] (φ : S ≃* S') {U E : Subgroup S}
    (h : K21dConcl (U.map φ.toMonoidHom) (E.map φ.toMonoidHom)) : K21dConcl U E := by
  obtain ⟨x', hx', y', hy', hx1, hy1, hne⟩ := h
  obtain ⟨x, hxE, rfl⟩ := Subgroup.mem_map.1 hx'
  obtain ⟨y, hyE, rfl⟩ := Subgroup.mem_map.1 hy'
  refine ⟨x, hxE, y, hyE, fun h => hx1 ?_, fun h => hy1 ?_, ?_⟩
  · simp [h]
  · simp [h]
  · rwa [card_triple_map, card_triple_map] at hne

theorem K21dHyp.map [Finite S] [Finite S'] (φ : S ≃* S') {U D E : Subgroup S}
    (h : K21dHyp U D E) :
    K21dHyp (U.map φ.toMonoidHom) (D.map φ.toMonoidHom) (E.map φ.toMonoidHom) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, u, hu, hinv⟩ := h
  refine ⟨RankThree.PartTwo.Late.kfParO8_sylow_map φ h1, Subgroup.map_mono h2, solvable_map_equiv φ h3, Subgroup.map_mono h4,
    GLTheoremA.KD264Lie.isElemAbelian_three_map φ h5, ?_, φ u, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective φ.injective]
    exact h6
  · rw [Subgroup.mem_inf] at hu ⊢
    exact ⟨(mem_map_iff_symm φ U u).2 hu.1, (mem_normalizer_map_mulEquiv φ E u).2 hu.2⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.1 he'
    rw [MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul, ← map_mul, hinv e he, map_inv]

end Transport

theorem k21dGeomAt_of_mulEquiv {S S' : Type} [Group S] [Finite S] [Group S'] [Finite S']
    (φ : S ≃* S') (h : K21dGeomAt S') : K21dGeomAt S := by
  rw [k21dGeomAt_iff] at h ⊢
  intro U D E hUDE
  exact K21dConcl.of_map φ (h _ _ _ (K21dHyp.map φ hUDE))

end K21dA8Proof

end CFSG.LocalAnalysis.RankThreeUC.S15
