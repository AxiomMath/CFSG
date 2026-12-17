module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.Defs
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.JLocalAimg
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.ThmB52
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellDouble
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.ThmB52

public section

namespace CFSG.QuasithinUnique.Setup.CampbellJ

open CFSG.QuasithinUnique.Setup.Campbell

variable {G : Type*} [Group G] [Finite G] {k : Type*} [Field k] [Finite k] {S : Sylow 2 G}
  {ρ : G →* Matrix.SpecialLinearGroup (Fin 2) k} {ψ : Ecore G →* Multiplicative (Fin 2 → k)}
  {Λ : Subgroup (MulAut ↥(CFSG.Quasithin.thompsonJ (S : Subgroup G)))}
  {α : MulAut ↥(CFSG.Quasithin.thompsonJ (S : Subgroup G))} {A : Subgroup G} {g : G}

theorem DoubleSetupJ.facts71 (c : DoubleSetupJ S ρ ψ Λ α A g) :
    (∀ β ∈ Λ, aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) β (Fcore G) ≤ CFSG.pCore 2 G) ∧
    CFSG.Quasithin.IsMaxElemAbelian (CFSG.pCore 2 G) (B0J S α A) ∧
    CFSG.Quasithin.IsMaxElemAbelian (CFSG.pCore 2 G) (BbJ S α A g) ∧
    ⁅A, B0J S α A⁆ ≤ Zfix S ⊔
      aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Zfix S) := by
  have hFQ : aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G) ≤ CFSG.pCore 2 G :=
    aimgJ_Fcore_le_core c.seed α (c.lam.vmod α c.hαΛ)
  have hV' : aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α.symm (Vmod G) ≤
      CFSG.pCore 2 G :=
    c.lam.vmod α.symm (by rw [← MulAut.inv_def]; exact Λ.inv_mem c.hαΛ)
  have hB0Q : CFSG.Quasithin.IsMaxElemAbelian (CFSG.pCore 2 G) (B0J S α A) := by
    rw [B0J_eq_BoneP_Seven1 c.seed α (c.lam.vmod α c.hαΛ) c.hA]
    exact (PartnerCoreJ.BoneP_isMax c.seed (partnerCoreJ_aimg c.seed α) hFQ c.hA).2.2
  have hcomm : ⁅A, B0J S α A⁆ ≤ Zfix S ⊔
      aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Zfix S) := by
    rw [B0J_eq_BoneP_Seven1 c.seed α (c.lam.vmod α c.hαΛ) c.hA]
    exact PartnerCoreJ.commutator_A_BoneP_le c.seed (partnerCoreJ_aimg c.seed α) c.hA c.hAQ
  have hA' : CFSG.Quasithin.IsMaxElemAbelian
      (cj (CFSG.Quasithin.thompsonJ (S : Subgroup G)) g) (B0J S α A) :=
    (isMaxElemAbelian_cj_thompsonJ_iff (S := S) g).mpr
      (c.seed.isMaxElemAbelian_cj_of_core hB0Q g)
  have h1 := isMaxElemAbelian_tr_Fcore_supJ c.seed α.symm g hA'
  have hBbQ : BbJ S α A g ≤ CFSG.pCore 2 G :=
    sup_le (cj_le_core (aimgJ_Fcore_le_core c.seed α.symm hV') g)
      ((inf_le_left : B0J S α A ⊓
        Subgroup.centralizer ((PminusJ S α g : Subgroup G) : Set G) ≤ B0J S α A).trans hB0Q.1)
  have hBb' : CFSG.Quasithin.IsMaxElemAbelian (CFSG.pCore 2 G) (BbJ S α A g) :=
    isMaxElemAbelian_core_of_le_cj (core_le_sylow S)
      ((isMaxElemAbelian_cj_thompsonJ_iff (S := S) g).mp h1) hBbQ
  exact ⟨fun β hβ => aimgJ_Fcore_le_core c.seed β (c.lam.vmod β hβ), hB0Q, hBb', hcomm⟩

end CFSG.QuasithinUnique.Setup.CampbellJ

end
