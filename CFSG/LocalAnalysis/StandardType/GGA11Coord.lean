module

public import CFSG.LocalAnalysis.StandardType.GGA11FrameDefs
public import CFSG.LocalAnalysis.StandardType.GGA8NbrLModel
public import CFSG.LocalAnalysis.StandardType.GGA8NbrKFrame
public import CFSG.LocalAnalysis.StandardType.GGA8NbrKAut
public import CFSG.LocalAnalysis.StandardType.GGA8NbrOrder73
public import CFSG.LocalAnalysis.StandardType.GGA8NbrCoordLift
import CFSG.Shared.LocalAnalysis.StandardType.GGA8NbrOrder73

public section

open CFSG CFSG.Assembly CFSG.StandardType CFSG.StandardType.A8Coord Matrix

namespace CFSG.StandardType.A11

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem a11CoordInput_of_glue
    (hG : A11GlueExtInput) : A11CoordInput := by
  intro hMp hLB G _ _ B Bs x L D J hR hA
  obtain ⟨hcfg, hOp, hInn, hNT, hd, hnotLevi⟩ := hR
  obtain ⟨-, hmodL, y, K, hnb, hKm, hnotRefl⟩ := hA
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hxBs : x ∈ Bs := hcfg.tableB_facts.2.2.1
  have hyBs : y ∈ Bs := hcfg.2.1.1 hnb.1.2.1
  have hx1 : x ≠ 1 := by
    intro h
    have h7 := hcfg.orderOf_x
    rw [h, orderOf_one] at h7
    omega
  have hCJ := a11_bstar_inf_centralizer_J_le hMp hcfg hInn.1 hmodL hnb
  obtain ⟨φ, hrange, hker, hdiag, hJ⟩ := ggA8Nbr_exists_lift_L hMp hcfg hInn.1 hmodL hnb
  have hφinj := a8ca_phi_injective φ hker
  obtain ⟨ιL, hLx, hL, hLJ⟩ := A8Coord.ggA8Nbr_lModel hcfg.2.1.2.1 hcfg.2.1.2.2.2
    (GGConfig.bstar_inf_centralizer_L hcfg) hx1 hxBs φ hrange hker hdiag hJ
  have hJK : J ≤ K := le_of_ggNbr hLB hcfg.1 hcfg.2.2 (a8ca_seven_dvd_card φ hφinj hJ) hnb
  obtain ⟨ρ, ιK, hF⟩ := A8Coord.ggA8Nbr_kFrame hMp hcfg hnb (hInn.2 y K hnb) hKm hJK hCJ hyBs
  have hyK : ∀ k ∈ K, y * k = k * y := fun k hk =>
    (Subgroup.mem_centralizer_singleton_iff.mp (hnb.1.2.2.2.1 hk)).symm
  have hK := A8Coord.ggA8Nbr_kAut hyBs hyK hF
  have hJcent : ∀ g ∈ J, ∀ d ∈ D, g * d = d * g := by
    intro g hg d hd
    have h1 : g ∈ Subgroup.centralizer (D : Set G) :=
      (Subgroup.mem_inf.mp (hcfg.2.2.1.2.2.2.2.2.1.1 hg)).2
    exact (Subgroup.mem_centralizer_iff.mp h1 d hd).symm
  have hxD : x ∈ D := by
    rw [hnb.2.1]
    exact Subgroup.subset_closure (Set.mem_insert _ _)
  have hyD : y ∈ D := by
    rw [hnb.2.1]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hJx : ∀ ψ ∈ ggAutomizer J Bs, ψ ⟨x, hxBs⟩ = ⟨x, hxBs⟩ := by
    intro ψ hψ
    have hle : ggAutomizer J Bs ≤ MulAction.stabilizer (MulAut ↥Bs) (⟨x, hxBs⟩ : ↥Bs) := by
      rw [ggAutomizer, Subgroup.closure_le]
      rintro χ ⟨g, hgJ, -, hg⟩
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, MulAut.smul_def]
      apply Subtype.ext
      rw [hg ⟨x, hxBs⟩]
      change g * x * g⁻¹ = x
      rw [hJcent g hgJ x hxD, mul_inv_cancel_right]
    have h1 := hle hψ
    rwa [MulAction.mem_stabilizer_iff, MulAut.smul_def] at h1
  obtain ⟨w, hwJ, hw73⟩ := A8Coord.exists_orderOf_seventythree_lowerBlock φ hφinj
  rw [hJ] at hwJ
  have hV := a8ca_hV hxBs hyBs (A8Coord.a8ja_not_mem_zpowers hcfg hnb) (hJK hwJ) hw73
    (hJcent w hwJ x hxD) (hJcent w hwJ y hyD) hF
  obtain ⟨ρ', ι, a, ha, hF', hxι, hLperm, hJperm⟩ :=
    hG (Bs := Bs) (L := L) (K := K) (J := J) hNT hJK ⟨x, hxBs⟩ y hyBs hJx ρ ιK ιL hF hK hV hLx hL hLJ
  exact ⟨y, K, hyBs, hxBs, ρ', ι, a, hnb, hJK, a8ca_seven_dvd_card φ hφinj hJ, ha, hF', hxι,
    hLperm, hJperm⟩

end CFSG.StandardType.A11

end
