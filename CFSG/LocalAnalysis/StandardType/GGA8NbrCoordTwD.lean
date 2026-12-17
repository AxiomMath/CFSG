module

public import CFSG.LocalAnalysis.StandardType.GGA8NbrCoordSplit
public import CFSG.LocalAnalysis.StandardType.GGA8NbrLabelsB
public import CFSG.LocalAnalysis.StandardType.GGA8NbrGlueB
public import CFSG.LocalAnalysis.StandardType.GGA8NbrCoordCase
public import CFSG.LocalAnalysis.StandardType.GGA8NbrOmLSide
import CFSG.Shared.LocalAnalysis.StandardType.GGA8NbrOrder73

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open Certificates.A8Nbr476 CFSG.StandardType.A8Coord

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem ggForkA8Coord2D4Input_of_mp
    (hMp : GGInnerDiagMpInput) (hLB : GGLBalanceInput) : GGForkA8Coord2D4Input := by
  intro G _ _ p B Bs x L D J hcfg hinn hNT hp y K hnb hKm hlab
  subst hp
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hmodL : StatedClassicalModel (L ⧸ Subgroup.center L) .POmegaMinus 4 2 3 :=
    statedClassicalModel_of_hasLabel_twD43 hlab
  have hxBs : x ∈ Bs := hcfg.tableB_facts.2.2.1
  have hyBs : y ∈ Bs := hcfg.2.1.1 hnb.1.2.1
  obtain ⟨hJK, hCJ, ⟨w, hwJ, hw73⟩, ιL, hLF⟩ :=
    ggA8Nbr_lSideOm hMp hLB hcfg hinn.1 hmodL hnb hKm
  obtain ⟨ρ, ιK, hF⟩ := A8Coord.ggA8Nbr_kFrame hMp hcfg hnb (hinn.2 y K hnb) hKm hJK hCJ hyBs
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
  have hV := a8ca_hV hxBs hyBs (A8Coord.a8ja_not_mem_zpowers hcfg hnb) (hJK hwJ) hw73
    (hJcent w hwJ x hxD) (hJcent w hwJ y hyD) hF
  obtain ⟨c, ι, hc, hc1, hgens⟩ :=
    A8Coord.ggA8Nbr_glueB hNT hJK ⟨x, hxBs⟩ hJx ιK ιL hK hV hLF
  exact ⟨c, ι, hc, hgens, fun h => by rw [hc1] at h; exact absurd h (by decide)⟩

end CFSG.StandardType

end
