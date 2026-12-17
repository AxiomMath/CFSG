module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.FinalTheorem
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Foundations.Basic
public import CFSG.GroupTheory.ABGQGroups.Defs
public import CFSG.GroupTheory.QuasiDihedralFusion.Transport

public section

namespace CFSG.QuasiDihedralFusion

open CFSG.Open CFSG.Semidihedral CFSG.Wreathed CFSG.GorensteinWalter CFSG.ABGQGroups

universe u v

section GW

theorem gw_cases
    {G : Type} [Group G] [Finite G] (hD : HasDihedralSylowTwo G)
    (hO : CFSG.oddCore G = ⊥) :
    IsPGroup 2 G ∨ Nonempty (G ≃* alternatingGroup (Fin 7)) ∨
      ∃ (F : Type) (_ : Field F) (_ : Finite F), IsOddPrimePower (Nat.card F) ∧
        ∃ L : Subgroup G, L.Normal ∧ Odd L.index ∧
          (Nonempty (L ≃* PSL2 F) ∨ Nonempty (L ≃* PGL2 F)) := by
  have hO2 : CFSG.pPrimeCore 2 G = ⊥ := (ComponentClassification.BMCase.gmat_oddCore_eq_pPrimeCore_two G) ▸ hO
  let qE : (G ⧸ CFSG.pPrimeCore 2 G) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hO2).trans QuotientGroup.quotientBot
  rcases CFSG.GorensteinWalter.gorensteinWalter G hD with
    ⟨_, hQ⟩ | ⟨_, ⟨e7⟩⟩ | ⟨_, K, hK, L', hL'n, hL'idx, hL'model⟩
  · exact Or.inl (hQ.of_equiv qE)
  · exact Or.inr (Or.inl ⟨qE.symm.trans e7⟩)
  · right
    right
    refine ⟨K, inferInstance, inferInstance, hK, L'.map qE.toMonoidHom,
      hL'n.map _ qE.surjective, ?_, ?_⟩
    · rw [index_map_mulEquiv]
      exact hL'idx
    · let eL : L' ≃* L'.map qE.toMonoidHom := L'.equivMapOfInjective _ qE.injective
      rcases hL'model with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact Or.inl ⟨eL.symm.trans e⟩
      · exact Or.inr ⟨eL.symm.trans e⟩

end GW

section Structure

end Structure

end CFSG.QuasiDihedralFusion
