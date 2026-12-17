module

public import CFSG.GH74.QTGen4.DCopy.Quasithin.Vol2.Ch12Sec2Statements
public import CFSG.GH74.QTGen4.DCopy.Quasithin.Vol2.Ch12Sec2Lem7OneS331

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.QuasithinUnique

variable {G : Type} [Group G] [CFSG.GH74.QTGen4.Finite4 G]

namespace Lem7

theorem centralizer_le_normalizer_F4 (h1226 : Stmt12_2_6_F4) {T L V : Subgroup G}
    (hH : Hyp1223 G T L V)
    (hCZ : Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤
      Subgroup.normalizer (L : Set G))
    (hZV : quasithinOmegaOneCenter T ⊓ V ≠ ⊥) :
    Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤
      Subgroup.normalizer (V : Set G) := by
  have hCU : Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤
      Subgroup.normalizer ((quasithinOmegaOneCenter T ⊓ V : Subgroup G) : Set G) :=
    (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr inf_le_left)).trans
      (Subgroup.centralizer_le_normalizer _)
  have h := (h1226 G T L V hH).2 _ _ hZV inf_le_right hCU
  intro x hx
  have hx' : x ∈ Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ⊓
      Subgroup.normalizer (L : Set G) := ⟨hx, hCZ hx⟩
  rw [h] at hx'
  exact hx'.2

end Lem7

open Lem7

theorem stmt12_2_7_one_F4 (h331 : Stmt3_3_1_F4) (h1222 : Stmt12_2_2_F4) (h1226 : Stmt12_2_6_F4)
    {T L V H : Subgroup G} (hH : Hyp1223 G T L V)
    (hCZ : Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤
      Subgroup.normalizer (L : Set G))
    (hHs : IsHStar T (Subgroup.normalizer (L : Set G)) H) :
    IsPrimeReduced 2 ((VZ T H).subgroupOf H) ∧
      T ⊓ Subgroup.centralizer (VZ T H : Set G) = pCoreOf 2 H ∧
      pCoreOf 2 H ≤ H ⊓ Subgroup.centralizer (VZ T H : Set G) ∧
      H ⊓ Subgroup.centralizer (VZ T H : Set G) ≤
        kerIn (H ⊓ Subgroup.normalizer (V : Set G)) H := by
  have hU := isTwoReducedIn_VZ hH hHs
  have hmin := minParabolic_F4 h331 hH hHs

  obtain ⟨-, -, hall⟩ := ((h1222 G T hH.simple hH.nonabelian hH.qtke hH.sylow).resolve_left
    hH.notAlt) L hH.maximal hH.faithful hH.quasisimple
  obtain ⟨⟨hVT, hTV, hred, -⟩, -, -, -, -⟩ := hall V hH.irrPlus
  have hVLT : V ≤ L ⊔ T := hVT.trans le_sup_right
  have hV2 : ∀ v ∈ V, v ^ 2 = 1 := fun v hv => by
    have := hred.2.1
    have h2 := CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := V.subgroupOf (L ⊔ T))
      (⟨v, hVLT hv⟩ : ↥(L ⊔ T)) (Subgroup.mem_subgroupOf.mpr hv)
    simpa using congrArg Subtype.val h2
  have hZV := omegaOneCenter_inf_ne_bot hH.sylow.1 hVT hTV hH.irrPlus.2.1 hV2
  have hCN := centralizer_le_normalizer_F4 h1226 hH hCZ hZV
  refine ⟨(isTwoReducedIn_iff_isPrimeReduced_subgroupOf.mp hU).2,
    hmin.inf_centralizer_eq_pCoreOf hU (not_le_centralizer_VZ hCZ hHs),
    le_inf (CFSG.LieType.BorelTits.pCoreOf_le 2 H) (A4.pCoreOf_le_centralizer_of_isTwoReducedIn hU), ?_⟩

  intro x hx
  rw [mem_kerIn]
  intro b hb
  have hbx : b * x * b⁻¹ ∈ Subgroup.centralizer (VZ T H : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy' : b⁻¹ * y * b ∈ VZ T H := by
      have := (Subgroup.mem_normalizer_iff.mp (hU.2.1 (H.inv_mem hb)) y).mp hy
      simpa using this
    have h1 := Subgroup.mem_centralizer_iff.mp hx.2 _ hy'
    calc y * (b * x * b⁻¹) = b * ((b⁻¹ * y * b) * x) * b⁻¹ := by group
      _ = b * (x * (b⁻¹ * y * b)) * b⁻¹ := by rw [h1]
      _ = b * x * b⁻¹ * y := by group
  exact ⟨H.mul_mem (H.mul_mem hb hx.1) (H.inv_mem hb), hCN (centralizer_VZ_le T H hbx)⟩

end CFSG.Quasithin.H13
