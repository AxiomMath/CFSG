module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.Defs
public import CFSG.Quasithin.Background.C118PartnerB
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.JLocalAimg
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellJ.ThmB52

namespace CFSG.QuasithinUnique.Setup.CampbellJ
open CFSG.QuasithinUnique.Setup.Campbell
variable {G : Type*} [Group G] [Finite G] {k : Type*} [Field k] [Finite k] {S : Sylow 2 G} {ρ : G →* Matrix.SpecialLinearGroup (Fin 2) k} {ψ : Ecore G →* Multiplicative (Fin 2 → k)} {α : MulAut ↥(CFSG.Quasithin.thompsonJ (S : Subgroup G))} {A : Subgroup G}

public theorem B0J_eq_BoneP_Seven1 (h : IsSeed S ρ (Ecore G) ψ)
    (α : MulAut ↥(CFSG.Quasithin.thompsonJ (S : Subgroup G)))
    (hV : aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Vmod G) ≤ CFSG.pCore 2 G)
    {A : Subgroup G} (hA : CFSG.Quasithin.IsMaxElemAbelian (S : Subgroup G) A) :
    B0J S α A = CFSG.Quasithin.BoneP
      (aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G)) A := by
  have hFaJ := aimgJ_Fcore_le_thompsonJ_core h α hV
  have hFFa : ∀ x ∈ Fcore G,
      ∀ w ∈ aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G), x * w = w * x :=
    fun x hx w hw => (Fcore_commute_thompsonJ_core hx (hFaJ hw)).symm
  apply le_antisymm
  · refine sup_le (sup_le (PartnerCoreJ.Fcore_le_BoneP h (partnerCoreJ_aimg h α)
      (aimgJ_Fcore_le_core h α hV) A) le_sup_left) ?_
    rintro x ⟨hxA, hxc⟩
    have hxF : x ∈ A ⊓ Subgroup.centralizer (Fcore G : Set G) :=
      ⟨hxA, Subgroup.mem_centralizer_iff.mpr fun f hf =>
        Subgroup.mem_centralizer_iff.mp hxc f (Subgroup.mem_sup_left hf)⟩
    rw [h.inf_centralizer_Fcore hA] at hxF
    apply Subgroup.mem_sup_right
    refine ⟨Subgroup.mem_sup_left hxF, Subgroup.mem_centralizer_iff.mpr fun w hw => ?_⟩
    exact Subgroup.mem_centralizer_iff.mp hxc w (Subgroup.mem_sup_right hw)
  · have hle1 : aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G) ≤
        Fcore G ⊔ aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G) := le_sup_right
    refine sup_le (hle1.trans le_sup_left) (fun u hu => ?_)
    obtain ⟨huB, huc⟩ := hu
    have hFB0 : Fcore G ≤ B0J S α A := le_sup_left.trans le_sup_left
    have hcommAF : ∀ x ∈ A ⊓ CFSG.pCore 2 G, ∀ y ∈ Fcore G, x * y = y * x := by
      intro x hx y hy
      have : x ∈ A ⊓ Subgroup.centralizer (Fcore G : Set G) := by
        rw [h.inf_centralizer_Fcore hA]; exact hx
      exact (Subgroup.mem_centralizer_iff.mp this.2 y hy).symm
    obtain ⟨a, ha, f, hf, rfl⟩ := mem_sup_of_commute hcommAF huB
    have hac : a ∈ Subgroup.centralizer ((Fcore G ⊔
        aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G) : Subgroup G) : Set G) := by
      refine EvenSmallLie.UnitarySix.YamadaEnd.mem_centralizer_sup (fun x hx => (hcommAF a ha x hx).symm) (fun w hw => ?_)
      have h1 := Subgroup.mem_centralizer_iff.mp huc w hw
      have h2 := hFFa f hf w hw
      calc w * a = w * (a * f) * f⁻¹ := by group
        _ = (a * f) * w * f⁻¹ := by rw [h1]
        _ = a * (f * w) * f⁻¹ := by group
        _ = a * (w * f) * f⁻¹ := by rw [h2]
        _ = a * w := by group
    exact mul_mem (Subgroup.mem_sup_right
      (⟨ha.1, hac⟩ : a ∈ A ⊓ Subgroup.centralizer ((Fcore G ⊔
        aimg (CFSG.Quasithin.thompsonJ (S : Subgroup G)) α (Fcore G) : Subgroup G) : Set G)))
      (hFB0 hf)

end CFSG.QuasithinUnique.Setup.CampbellJ
