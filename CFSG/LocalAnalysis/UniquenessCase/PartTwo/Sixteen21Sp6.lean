module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21Star
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21Inputs
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenTwo
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenT7Aut
public import CFSG.Quasithin.Background.D2Coprime
public import CFSG.LocalAnalysis.SectionRank.EvenCover.Catalog
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiData
public import CFSG.LocalAnalysis.SectionRank.OddCover.CatalogOdd
public import CFSG.LocalAnalysis.SectionRank.SectionAssemblyBase
public import CFSG.LocalAnalysis.SectionRank.Sporadic.MathieuLocalBase
public import CFSG.LocalAnalysis.SectionRank.TitsCover
public import CFSG.Monster.Code.Weights
public import CFSG.Quasithin.Background.A3ComponentsAmbient
public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.Background.B1Restrict
public import CFSG.Quasithin.Background.B4Statement
public import CFSG.Quasithin.EmptyFaithful.Setting
public import CFSG.Sporadic.J4.Simple
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M24
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.IV.ComplementTransfer
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.proposition_4_c
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Proposition82
public import Certificates.Certificate43
public import Certificates.Data.CFSGNative.SectionRank.J4Local
public meta import Certificates.Data.CFSGNative.SectionRank.J4Local
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

namespace Sixteen21

theorem exists_orderOf_fix_of_index_lt {U : Type*} [Group U] [Finite U]
    {X : Subgroup (MulAut U)} {p : ℕ} (hp : p.Prime)
    (hX : ∀ H : Subgroup X, H.index < Nat.card U → p ∣ Nat.card H) (hU : 1 < Nat.card U)
    (u : U) : ∃ φ ∈ X, orderOf φ = p ∧ φ u = u := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp hU
  have : Finite X := inferInstance
  have horbit : (MulAction.orbit X u).ncard < Nat.card U := by
    refine Set.ncard_lt_card ?_
    intro huniv
    rcases eq_or_ne u 1 with rfl | hu
    · obtain ⟨w, hw⟩ := exists_ne (1 : U)
      have hwmem : w ∈ MulAction.orbit X (1 : U) := by rw [huniv]; exact Set.mem_univ w
      rw [MulAction.mem_orbit_iff] at hwmem
      obtain ⟨φ, hφ⟩ := hwmem
      exact hw (by simpa [Subgroup.smul_def, MulAut.smul_def] using hφ.symm)
    · have h1mem : (1 : U) ∈ MulAction.orbit X u := by rw [huniv]; exact Set.mem_univ 1
      rw [MulAction.mem_orbit_iff] at h1mem
      obtain ⟨φ, hφ⟩ := h1mem
      have hφ' : ((φ : X) : MulAut U) u = 1 := hφ
      exact hu (((φ : X) : MulAut U).injective (by rw [hφ', map_one]))
  have hidx : (MulAction.stabilizer X u).index < Nat.card U := by
    rw [MulAction.index_stabilizer X u]
    exact horbit
  have hdvd : p ∣ Nat.card (MulAction.stabilizer X u) := hX _ hidx
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine ⟨((s : X) : MulAut U), (s : X).2, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe (H := X) (a := (s : X)),
      Subgroup.orderOf_coe (H := MulAction.stabilizer X u) (a := s), hs]
  · have hsfix : s • u = u := MulAction.mem_stabilizer_iff.mp s.2
    simpa [Subgroup.smul_def, MulAut.smul_def] using hsfix

theorem card_vStar_of_case8 {D : Data G} {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hc : Case167_8 D V₀ V hV L) : Nat.card (vStar D.M V₀ V hV L) = 2 ^ 8 := by
  have hsq : ∀ w : ↥(⊤ : Subgroup (vStar D.M V₀ V hV L)), w ^ 2 = 1 := by
    intro w
    refine Subtype.ext ?_
    simpa using s15_LP_vtil_sq_eq_one (v1Sub D.M V₀ V hV L) V hV
      (w : vStar D.M V₀ V hV L)
  have hcard :=
    CFSG.Quasithin.card_eq_two_pow_rk (V := ↥(⊤ : Subgroup (vStar D.M V₀ V hV L))) hsq
  rw [← Subgroup.card_top (G := vStar D.M V₀ V hV L), hcard, hc.2.1]

theorem forall_fix_vStar_of_case8 (hSp : RSp6SmallIndex) {D : Data G} (h1217 : R1217 D)
    {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V) (h151 : Hyp151 D V₀ V L)
    (hc : Case167_8 D V₀ V hV L) :
    ∀ w : vStar D.M V₀ V hV L, ∃ φ ∈ lStar D.M V₀ V hV L, orderOf φ = 3 ∧ φ w = w := by
  obtain ⟨-, K, hKfield, hKfinite, hKcard, ⟨e₂⟩⟩ := hc.1
  let := hKfield
  let := hKfinite
  have hK2 : Nat.card K = 2 := by simpa using hKcard
  obtain ⟨e₁⟩ := nonempty_lStar_equiv_lBar D h1217 h151 hV
  have e₂' : ↥(lBar V₀ V hV L) ≃* ↥(StatedSp 3 K) := e₂
  let e : ↥(lStar D.M V₀ V hV L) ≃* ↥(StatedSp 3 K) := e₁.trans e₂'
  intro w
  refine exists_orderOf_fix_of_index_lt (U := vStar D.M V₀ V hV L)
    (X := lStar D.M V₀ V hV L) (p := 3) Nat.prime_three ?_ ?_ w
  · intro H hH
    have hH' : H.index < 256 := by
      rwa [card_vStar_of_case8 hV hc] at hH
    have hle : (H.map (e : ↥(lStar D.M V₀ V hV L) →* ↥(StatedSp 3 K))).index ≤ 255 := by
      rw [Subgroup.index_map_equiv H e]
      omega
    have hdvd := hSp K hK2 (H.map (e : ↥(lStar D.M V₀ V hV L) →* ↥(StatedSp 3 K))) hle
    rwa [Subgroup.card_map_of_injective (K := H) e.injective] at hdvd
  · rw [card_vStar_of_case8 hV hc]
    norm_num

theorem one_le_pRank_of_case8 (hSp : RSp6SmallIndex) {D : Data G} (h1217 : R1217 D)
    {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V) (h16 : Hyp16 D V₀ V)
    (h151 : Hyp151 D V₀ V L) (hc : Case167_8 D V₀ V hV L) :
    ∀ v ∈ V, v ≠ 1 → 1 ≤ CFSG.Open.pRank 3 (D.M ⊓ centralizer ({v} : Set G)) := by
  have h3 : 3 ∈ D.sig := by rw [hc.2.2.1]; simp
  exact one_le_pRank_of_forall_fix_vStar hV h16 h151 Nat.prime_three (by norm_num)
    (D.sig_rank 3 h3) (forall_fix_vStar_of_case8 hSp h1217 hV h151 hc)

end Sixteen21

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
