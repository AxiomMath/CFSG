module

public import CFSG.LocalAnalysis.StandardType.GGForkJrPumpResidual
public import CFSG.LocalAnalysis.StandardType.GGAssemblyTwoHypSix
public import CFSG.LocalAnalysis.StandardType.GGNbrBalance
public import CFSG.LocalAnalysis.StandardType.GGTypeANbrLabels
public import CFSG.LocalAnalysis.StandardType.GGA8NbrCoordLift
public import CFSG.LocalAnalysis.StandardType.GGA8NbrLModel
public import CFSG.LocalAnalysis.StandardType.GGA8NbrKFrame
public import CFSG.LocalAnalysis.StandardType.GGA8NbrKAut
public import CFSG.LocalAnalysis.StandardType.GGA8NbrOrder73
public import CFSG.LocalAnalysis.StandardType.GGA8NbrGlue
import CFSG.Shared.LocalAnalysis.StandardType.GGA8NbrOrder73

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open Certificates.A8Nbr476

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def GGForkA8CoordA3Input : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGConfig p B Bs x L D J → GGInnerDiagAll p B Bs x L D J → GGNoTransvection p Bs → p = 7 →
      ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K →
        StatedClassicalModel (K ⧸ Subgroup.center K) .PSL 9 2 1 →
        GGHasLabel ⟨.A, 3, 3⟩ (L ⧸ Subgroup.center L) →
        ∃ (c : Case) (ι : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)), c ∈ allCases ∧
          (∀ k : Fin 6, ∃ φ ∈ ggAutomizer L Bs ⊔ ggAutomizer K Bs, ∀ b : ↥Bs,
            ι (Additive.ofMul (φ b)) = Matrix.vecMul (ι (Additive.ofMul b)) (gens c k)) ∧
          (c.1 = true → StatedClassicalModel (L ⧸ Subgroup.center L) .PSL 4 2 3)

@[expose] def GGForkA8CoordRestInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G),
    GGConfig p B Bs x L D J → GGInnerDiagAll p B Bs x L D J → GGNoTransvection p Bs → p = 7 →
      ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K →
        StatedClassicalModel (K ⧸ Subgroup.center K) .PSL 9 2 1 →
        (GGHasLabel ⟨.C, 3, 3⟩ (L ⧸ Subgroup.center L) ∨
          GGHasLabel ⟨.twD, 4, 3⟩ (L ⧸ Subgroup.center L)) →
        ∃ (c : Case) (ι : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)), c ∈ allCases ∧
          (∀ k : Fin 6, ∃ φ ∈ ggAutomizer L Bs ⊔ ggAutomizer K Bs, ∀ b : ↥Bs,
            ι (Additive.ofMul (φ b)) = Matrix.vecMul (ι (Additive.ofMul b)) (gens c k)) ∧
          (c.1 = true → StatedClassicalModel (L ⧸ Subgroup.center L) .PSL 4 2 3)

theorem ggForkA8CoordInput_of_split (hA : GGForkA8CoordA3Input) (hR : GGForkA8CoordRestInput) :
    GGForkA8CoordInput :=
  fun G _ _ p B Bs x L D J h1 h2 h3 hp y K hK hKm hL =>
    hL.elim (hA G p B Bs x L D J h1 h2 h3 hp y K hK hKm)
      (hR G p B Bs x L D J h1 h2 h3 hp y K hK hKm)

theorem ggForkA8CoordA3Input_of_mp
    (hMp : GGInnerDiagMpInput) (hLB : GGLBalanceInput) : GGForkA8CoordA3Input := by
  intro G _ _ p B Bs x L D J hcfg hinn hNT hp y K hnb hKm hlab
  subst hp
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hmodL : StatedClassicalModel (L ⧸ Subgroup.center L) .PSL 4 2 3 :=
    statedClassicalModel_of_hasLabel_typeA (n := 3) (f := 3)
      ⟨by norm_num, by norm_num, fun h => by simp at h⟩ hlab
  have hxBs : x ∈ Bs := hcfg.tableB_facts.2.2.1
  have hyBs : y ∈ Bs := hcfg.2.1.1 hnb.1.2.1
  have hx1 : x ≠ 1 := by
    intro h
    have h7 := hcfg.orderOf_x
    rw [h, orderOf_one] at h7
    omega
  have hCJ := a11_bstar_inf_centralizer_J_le hMp hcfg hinn.1 hmodL hnb
  obtain ⟨φ, hrange, hker, hdiag, hJ⟩ := ggA8Nbr_exists_lift_L hMp hcfg hinn.1 hmodL hnb
  have hφinj := a8ca_phi_injective φ hker
  obtain ⟨ιL, hLx, hL, hLJ⟩ := A8Coord.ggA8Nbr_lModel hcfg.2.1.2.1 hcfg.2.1.2.2.2
    (GGConfig.bstar_inf_centralizer_L hcfg) hx1 hxBs φ hrange hker hdiag hJ
  have hJK : J ≤ K := le_of_ggNbr hLB hcfg.1 hcfg.2.2 (a8ca_seven_dvd_card φ hφinj hJ) hnb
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
  obtain ⟨w, hwJ, hw73⟩ := A8Coord.exists_orderOf_seventythree_lowerBlock φ hφinj
  rw [hJ] at hwJ
  have hV := a8ca_hV hxBs hyBs (A8Coord.a8ja_not_mem_zpowers hcfg hnb) (hJK hwJ) hw73
    (hJcent w hwJ x hxD) (hJcent w hwJ y hyD) hF
  obtain ⟨c, ι, hc, -, hgens⟩ :=
    A8Coord.ggA8Nbr_glue hNT hJK ⟨x, hxBs⟩ hJx ιK ιL hK hV hLx hL hLJ
  exact ⟨c, ι, hc, hgens, fun _ => hmodL⟩

end CFSG.StandardType

end
